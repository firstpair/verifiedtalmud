import VerifiedTalmud.Catalog
/-! 75b:2–3. The first clause, where the father must prove that the blemishes arose after betrothal, follows Rabbi Yehoshua, who says we do not live by her mouth. The first flag marks Rabbi Yehoshua’s view, the second the father as the claimant. Rabbi Elazar (the Amora Rabbi Elazar ben Pedat, assumed from the Gemara context) says the clauses come from different tannaim: whatever the claimant, the two views assign the proof differently. -/
namespace Talmud.NotByHerMouthDoWeLive
open Catalog

def paragraph2 : List String := ["גמ׳", "טעמא", "דמייתי", "האב", "ראיה", "הא", "לא", "מייתי", "האב", "ראיה", "הבעל", "מהימן", "מני", "רבי", "יהושע", "היא", "דאמר", "לא", "מפיה", "אנו", "חיין"]
def paragraph3 : List String := ["אימא", "סיפא", "נכנסה", "לרשות", "הבעל", "הבעל", "צריך", "להביא", "ראיה", "טעמא", "דמייתי", "הבעל", "ראיה", "הא", "לא", "מייתי", "הבעל", "ראיה", "האב", "מהימן", "אתאן", "לר\"ג", "דאמר", "נאמנת", "א\"ר", "אלעזר", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustProve (yehoshuaView fatherClaims : Bool) : Bool := if yehoshuaView then fatherClaims else !fatherClaims

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 13).take 3 = ["רבי", "יהושע", "היא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 45).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 4 = ["לא", "מפיה", "אנו", "חיין"]) ∧
    (mustProve true true = true ∧ mustProve true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 48).take 6 = ["מי", "ששנה", "זו", "לא", "שנה", "זו"]) ∧
    (mustProve true f ≠ mustProve false f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NotByHerMouthDoWeLive
