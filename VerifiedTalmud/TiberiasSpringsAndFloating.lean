import VerifiedTalmud.Catalog
/-! 40b:11–12. Penalty 2 is Torah liability, 1 rabbinic lashes for rebelliousness. The flags say Torah law applies and rabbinic lashes apply. Rav Ḥisda exempts by Torah law, so Ravina’s “liable” means rabbinic lashes. Ravina has two catalog entries and is not linked. A baraita forbids swimming in a full pool on Shabbat, even one standing in a courtyard. The first flag says he lifted his feet and swam, the second that the pool was full. -/
namespace Talmud.TiberiasSpringsAndFloating
open Catalog

def paragraph11 : List String := ["אמר", "רבינא", "שמע", "מינה", "המבשל", "בחמי", "טבריה", "בשבת", "חייב", "דהא", "מעשה", "דר'", "לאחר", "גזירה", "הוה", "ואמר", "ליה", "טול", "בכלי", "שני", "ותן", "איני", "והאמר", "רב", "חסדא", "המבשל", "בחמי", "טבריה", "בשבת", "פטור", "מאי", "חייב", "נמי", "דקאמר", "מכת", "מרדות"]
def paragraph12 : List String := ["א\"ר", "זירא", "אנא", "חזיתיה", "לר'", "אבהו", "דשט", "באמבטי", "ולא", "ידענא", "אי", "עקר", "אי", "לא", "עקר", "פשיטא", "דלא", "עקר", "דתניא", "לא", "ישוט", "אדם", "בבריכה", "מלאה", "מים", "ואפי'", "עומדת", "בחצר", "לא", "קשיא", "הא"]

def words : List String := paragraph11 ++ paragraph12
abbrev penalty (torahLaw rabbinicLashes : Bool) : Nat := if torahLaw then 2 else if rabbinicLashes then 1 else 0
abbrev mayFloat (liftedFeet poolFull : Bool) : Bool := !(liftedFeet && poolFull)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 22).take 4 = ["והאמר", "רב", "חסדא", "המבשל"]) else
  if p = «rav-zera» then decide ((words.drop 36).take 3 = ["א\"ר", "זירא", "אנא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 40).take 3 = ["לר'", "אבהו", "דשט"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 30).take 6 = ["מאי", "חייב", "נמי", "דקאמר", "מכת", "מרדות"]) ∧
    (penalty false true = 1 ∧ penalty true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 55).take 6 = ["לא", "ישוט", "אדם", "בבריכה", "מלאה", "מים"]) ∧
    (mayFloat false p = true ∧ mayFloat true true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TiberiasSpringsAndFloating
