module

public import HNS
public import Solution

@[expose] public section

/- The compared theorem, the endpoints of the development and the components
taken from the two upstream developments: closed-term axiom audits. -/

#check @HyperlinearNotSofic.exists_countable_hyperlinear_not_sofic

-- The compared theorem.
#print axioms HyperlinearNotSofic.exists_countable_hyperlinear_not_sofic

-- The two halves for the witness, and its countability.
#print axioms HNS.wit_hyperlinear_models
#print axioms HNS.wit_not_sofic_models
#print axioms HNS.wit_not_sofic
#print axioms HNS.wit_countable

-- The non-sofic half: the criterion and its inputs.
#print axioms HNS.not_sofic_of_actors
#print axioms HNS.Stage.false
#print axioms HNS.sofic_of_models
#print axioms HNS.gamma_hasT
#print axioms HNS.gamma_kazhdanPair
#print axioms HNS.gamma_fg
#print axioms HNS.gamma_infinite

-- The hyperlinear half: the induced representations and the character sums.
#print axioms HNS.cosetRep_mul
#print axioms HNS.cosetRep_mem_unitaryGroup
#print axioms HNS.cosetRep_dist_far
#print axioms HNS.cosetRep_dist_central
#print axioms HNS.two_sub_le_avg
#print axioms HNS.avg_normSq_le

-- Upstream: the Ershov–Jaikin-Zapirain theorem (SauersML/group-approximation).
#print axioms GroupApproximation.Pestov91.hasKazhdanPropertyT_of_surjective

-- Upstream: Kun's decomposition and the cluster-group improvement (openai/ten-proofs).
#print axioms SoficGroups.KunSourceUnconditionalFullDecomposition.exists_source_full_finpartition_sequence_of_kazhdan
#print axioms SoficGroups.KunUniformCompletedRootRadiusImprovement.exists_uniform_radius_hasAlmostCentralizerImprovement
