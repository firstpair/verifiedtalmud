import VerifiedTalmud.Catalog
/-! 120a:15–16. Rule 0 is notar, 1 intent beyond the time, 2 impurity; the mishna says these three are the same at both altars. Rule 3 stands for any rule the mishna does not list. The Torah says both of piggul and of meat left over “it shall be burned”: just as piggul is disqualified at a private altar, so is meat left beyond its time. The first flag marks piggul, the second meat left over. -/
namespace Talmud.LeftoverTimeAtTheSmallAltar
open Catalog

def paragraph15 : List String := ["אבל", "נותר", "והזמן", "והטמא", "שוין", "בזה", "ובזה:"]
def paragraph16 : List String := ["ת\"ר", "מנין", "לעשות", "זמן", "בבמה", "קטנה", "כבמה", "גדולה", "(אמרה", "תורה", "לן", "ישרף)", "ופיגול", "ישרף", "מה", "פיגול", "פסול", "בבמה", "אף", "לן", "פסול", "בבמה"]

def words : List String := paragraph15 ++ paragraph16
abbrev sameAtBoth (rule : Nat) : Bool := decide (rule ≤ 2)
abbrev disqualifiedAtSmall (piggul leftOver : Bool) : Bool := piggul || leftOver

theorem textualCase  :
    ((words.drop 1).take 5 = ["נותר", "והזמן", "והטמא", "שוין", "בזה"]) ∧
    (sameAtBoth 0 = true ∧ sameAtBoth 2 = true ∧ sameAtBoth 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p l : Bool) :
    ((words.drop 21).take 8 = ["מה", "פיגול", "פסול", "בבמה", "אף", "לן", "פסול", "בבמה"]) ∧
    (disqualifiedAtSmall p true = true ∧ disqualifiedAtSmall true l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.LeftoverTimeAtTheSmallAltar
