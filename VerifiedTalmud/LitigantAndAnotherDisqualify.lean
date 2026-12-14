import VerifiedTalmud.Catalog
/-! 23b:5–6. The first flag marks the litigant coming to disqualify the witnesses and the second another person coming with him. Rabbi Elazar requires both. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat. The Gemara objects that the litigant has an interest in his testimony, so he is not counted. The first input counts the litigant (zero when he is interested); with him uncounted, a single other person makes only one witness. -/
namespace Talmud.LitigantAndAnotherDisqualify
open Catalog

def paragraph5 : List String := ["אמר", "ר'", "אלעזר", "בבא", "הוא", "ואחר", "לפוסלן"]
def paragraph6 : List String := ["כל", "כמיניה", "נוגע", "בעדותו", "הוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev elazarCase (litigant another : Bool) := litigant && another
abbrev countedWitnesses (litigantCounted others : Nat) : Nat := litigantCounted + others

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "אלעזר"]) else
  false

theorem textualCase (l a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 4 = ["בבא", "הוא", "ואחר", "לפוסלן"]) ∧
    (elazarCase l a = true ↔ l = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 3 = ["נוגע", "בעדותו", "הוא"]) ∧
    (countedWitnesses 0 1 = 1 ∧ countedWitnesses 0 n = n ∧ countedWitnesses 1 n = n + 1) := by
  refine ⟨by decide, ?_⟩
  unfold countedWitnesses
  omega

end Talmud.LitigantAndAnotherDisqualify
