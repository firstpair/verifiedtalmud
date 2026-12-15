import VerifiedTalmud.Catalog
/-! 17a:1–2. The first flag marks an intentional act, the second that the act is a substitution. In substitution the Torah treats the unwitting like the intentional, so the substitute takes effect either way. The first flag marks an animal fit for the altar, the second an eligible kind. These animals are not fit for the altar, so they are neither consecrated nor do they consecrate. The speaker, Rabbi Elazar, is left unnamed because which Rabbi Elazar the mishna means is not settled here. -/
namespace Talmud.UnwittingLikeWillfulInSubstitution
open Catalog

def paragraph1 : List String := ["לגזוז", "וליעבד", "ר'", "יוסי", "בר'", "יהודה", "אומר", "עשה", "שוגג", "כמזיד", "בתמורה", "ולא", "עשה", "שוגג", "כמזיד", "במוקדשין"]
def paragraph2 : List String := ["ר'", "אלעזר", "אומר", "הכלאי'", "והטרפה", "והיוצא", "דופן", "וטומטום", "ואנדרוגינוס", "לא", "קדושין", "ולא", "מקדישין"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableForSubstituting (intentional isSubstitution : Bool) : Bool := intentional || isSubstitution
abbrev consecrated (fitForAltar eligibleKind : Bool) : Bool := fitForAltar && eligibleKind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 2).take 4 = ["ר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 4 = ["עשה", "שוגג", "כמזיד", "בתמורה"]) ∧
    (liableForSubstituting i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 25).take 4 = ["לא", "קדושין", "ולא", "מקדישין"]) ∧
    (consecrated false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.UnwittingLikeWillfulInSubstitution
