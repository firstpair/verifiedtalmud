import VerifiedTalmud.Catalog
/-! 57b:3–4, 57b:5. Treat the phrase as asserting an exclusive stringency. A single instance for ordinary property can warrant the formula even if consecrated property has an additional stringency besides the one under discussion. The objection says misuse already changes the funds to ordinary property. The following alternatives of Rav Hoshaya and Rav Pappa, the latter citing Shmuel, therefore require different transactions. Track only whether the proposed money remains sacred. -/
namespace Talmud.WhichComparisonCanBeExclusive
open Catalog

def paragraph3 : List String := ["אי", "הכי", "היינו", "דקתני", "סיפא", "זה", "חומר", "בהדיוט", "מבהקדש", "ארבית", "ליתני", "נמי", "זה", "חומר", "בהקדש", "מבהדיוט", "אאונאה"]
def paragraph4 : List String := ["הכי", "השתא", "בשלמא", "זה", "חומר", "בהדיוט", "מבהקדש", "ותו", "לא", "אלא", "הקדש", "זה", "חומר", "ותו", "לא"]
def paragraph5 : List String := ["רבית", "דהקדש", "היכי", "דמי", "אילימא", "דאוזפיה", "גזבר", "מאה", "במאה", "ועשרים", "והלא", "מעל", "הגזבר", "וכיון", "שמעל", "הגזבר", "יצאו", "מעותיו", "לחולין", "והוו", "להו", "דהדיוט"]
def context57bp6 : List String := ["אמר", "רב", "הושעיא", "הכא", "במאי", "עסקינן", "כגון", "שקיבל", "עליו", "לספק", "סלתות", "מארבע", "ועמדו", "משלש", "כדתניא", "המקבל", "עליו", "לספק", "סלתות", "מארבע", "ועמדו", "משלש", "מספק", "מארבע", "משלש", "ועמדו", "מארבע", "מספק", "מארבע", "שיד", "הקדש", "על", "העליונה"]
def context57bp7 : List String := ["רב", "פפא", "אמר", "הכא", "באבני", "בנין", "המסורות", "לגזבר", "עסקינן", "כדשמואל", "דאמר", "שמואל", "בונין", "בחול", "ואח\"כ", "מקדישין:"]
def context57bp2 : List String := ["מיתיבי", "רבית", "ואונאה", "להדיוט", "ואין", "רבית", "ואונאה", "להקדש", "מי", "אלימא", "ממתניתין", "דאוקימנא", "בתורת", "אונאה", "ה\"נ", "רבית", "ודין", "אונאה", "להדיוט", "ואין", "רבית", "ודין", "אונאה", "להקדש"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

def soleContrast (additional : Nat) := 1 + additional = 1
def ordinary (misused consecrated : Bool) := misused || !consecrated

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((context57bp6.drop 0).take 3 = ["אמר", "רב", "הושעיא"]) else
  if p = «rav-pappa» then decide ((context57bp7.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((context57bp7.drop 10).take 2 = ["דאמר", "שמואל"]) else
  false

theorem wording (extra : Nat) :
    ((context57bp2.drop 15).take 4 = ["רבית", "ודין", "אונאה", "להדיוט"] ∧
     (words.drop 10).take 7 = ["ליתני", "נמי", "זה", "חומר", "בהקדש", "מבהדיוט", "אאונאה"] ∧
     (words.drop 26).take 6 = ["אלא", "הקדש", "זה", "חומר", "ותו", "לא"]) ∧
    (soleContrast 0 ∧ (¬ soleContrast extra ↔ 0 < extra)) := by
  refine ⟨by decide, ?_⟩
  unfold soleContrast
  omega

theorem treasurer (sacred : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 6 = ["אילימא", "דאוזפיה", "גזבר", "מאה", "במאה", "ועשרים"] ∧
     (words.drop 48).take 6 = ["יצאו", "מעותיו", "לחולין", "והוו", "להו", "דהדיוט"]) ∧
    (ordinary true sacred = true ∧ (ordinary false sacred = false ↔ sacred = true)) := by
  refine ⟨by decide, ?_⟩
  cases sacred <;> decide

end Talmud.WhichComparisonCanBeExclusive
