import VerifiedTalmud.Catalog
/-! 26a:1–2. A true flag marks the groom himself. His attendants and the wedding party remain obligated. A true flag marks one occupied with a commandment. Rabbi Ḥananya ben Akavya applies the rule to scribes and their dealers. -/
namespace Talmud.EngagedInCommandment
open Catalog

def paragraph1 : List String := ["משום", "רבי", "שילא", "אמרו", "חתן", "פטור", "והשושבינין", "וכל", "בני", "החופה", "חייבין"]
def paragraph2 : List String := ["תניא", "א\"ר", "חנניא", "בן", "עקביא", "כותבי", "ספרים", "תפילין", "ומזוזות", "הן", "ותגריהן", "ותגרי", "תגריהן", "וכל", "העוסקין", "במלאכת", "שמים", "לאתויי", "מוכרי", "תכלת", "פטורין", "מק\"ש", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה", "לקיים", "דברי", "ר'", "יוסי", "הגלילי", "שהיה", "רבי", "יוסי", "הגלילי", "אומר", "העוסק", "במצוה", "פטור", "מן", "המצוה"]

def words : List String := paragraph1 ++ paragraph2
abbrev exempt (engaged : Bool) := engaged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hananyah-b-akabia» then decide ((words.drop 13).take 3 = ["חנניא", "בן", "עקביא"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 44).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 4).take 7 = ["חתן", "פטור", "והשושבינין", "וכל", "בני", "החופה", "חייבין"]) ∧
    (exempt g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-hananyah-b-akabia» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 51).take 5 = ["העוסק", "במצוה", "פטור", "מן", "המצוה"]) ∧
    (exempt a = exempt b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EngagedInCommandment
