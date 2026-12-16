import VerifiedTalmud.Catalog
/-! 67a:16. A singular participle introduces a pair of first-person plural verbs. The second begins with a conjunction. The two verbs are followed by the two-word expression for idolatry. This records the formulation in the text. -/
namespace Talmud.ThePluralInvitationInTheMishnah
open Catalog

def words : List String := ["מתני׳", "המדיח", "זה", "האומר", "נלך", "ונעבוד", "עבודת", "כוכבים"]

abbrev speech119 := words.drop 4

theorem textualCase  :
    ((words.drop 0).take 4 = ["מתני׳", "המדיח", "זה", "האומר"] ∧
     (words.drop 4).take 2 = ["נלך", "ונעבוד"]) ∧
    (words[3]? = some "האומר" ∧ speech119[0]!.toList.head? = some 'נ' ∧ speech119[1]!.toList.take 2 = ['ו','נ']) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["נלך", "ונעבוד", "עבודת", "כוכבים"]) ∧
    (speech119.drop 2 = ["עבודת","כוכבים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePluralInvitationInTheMishnah
