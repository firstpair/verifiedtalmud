import VerifiedTalmud.Catalog
/-! 63b:22–23. The flags mark one swollen with hunger and one in Jerusalem. Elijah the Righteous went about among those swollen with hunger in Jerusalem. The inputs are the family’s size and the number who died. The child answers that none was left but himself, so of a family of n + 1, n died and one survives. -/
namespace Talmud.ElijahAndTheLastOfTheFamily
open Catalog

def paragraph22 : List String := ["ת\"ש", "(ויקרא", "כו,", "ד)", "ונתתי", "פגריכם", "על", "פגרי", "גלוליכם", "אמר", "אליהו", "הצדיק", "היה", "מחזר", "על", "תפוחי", "רעב", "שבירושלים", "פעם", "אחת", "מצא", "תינוק", "שהיה", "תפוח", "ומוטל", "באשפה"]
def paragraph23 : List String := ["אמר", "לו", "מאיזה", "משפחה", "אתה", "אמר", "לו", "ממשפחה", "פלונית", "אני", "אמר", "לו", "כלום", "נשתייר", "מאותה", "משפחה", "אמר", "לו", "לאו", "חוץ", "ממני", "אמר", "לו", "אם", "אני", "מלמדך", "דבר", "שאתה", "חי", "בו", "אתה", "למד", "אמר", "לו", "הן", "אמר", "לו", "אמור", "בכל", "יום", "שמע", "ישראל", "ה'", "אלהינו", "ה'", "אחד", "אמר", "לו"]

def words : List String := paragraph22 ++ paragraph23
abbrev searchedAmong (hungerSwollen inJerusalem : Bool) : Bool := hungerSwollen && inJerusalem
abbrev survivors (familySize perished : Nat) : Nat := familySize - perished

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 9).take 3 = ["אמר", "אליהו", "הצדיק"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     (words.drop 9).take 8 = ["אמר", "אליהו", "הצדיק", "היה", "מחזר", "על", "תפוחי", "רעב"]) ∧
    (searchedAmong true true = true ∧ searchedAmong true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «elijah» = true ∧
     (words.drop 38).take 4 = ["כלום", "נשתייר", "מאותה", "משפחה"]) ∧
    (survivors (n + 1) n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold survivors
  omega

end Talmud.ElijahAndTheLastOfTheFamily
