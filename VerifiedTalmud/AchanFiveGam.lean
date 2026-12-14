import VerifiedTalmud.Catalog
/-! 44a:2–3. The flag records sin. The reading keeps the name in both cases. Take five occurrences of the word and five books as the paragraph states. Rabbi Ila and Rabbi Yehuda bar Masparta, who transmit the reading, are not modeled. -/
namespace Talmud.AchanFiveGam
open Catalog

def paragraph2 : List String := ["(יהושע", "ז,", "יא)", "חטא", "ישראל", "אמר", "רבי", "אבא", "בר", "זבדא", "אע\"פ", "שחטא", "ישראל", "הוא", "אמר", "ר'", "אבא", "היינו", "דאמרי", "אינשי", "אסא", "דקאי", "ביני", "חילפי", "אסא", "שמיה", "ואסא", "קרו", "ליה"]
def paragraph3 : List String := ["(יהושע", "ז,", "יא)", "וגם", "עברו", "את", "בריתי", "אשר", "צויתי", "אותם", "גם", "לקחו", "מן", "החרם", "גם", "גנבו", "גם", "כחשו", "גם", "שמו", "בכליהם", "אמר", "ר'", "אילעא", "משום", "ר'", "יהודה", "בר", "מספרתא", "מלמד", "שעבר", "עכן", "על", "חמשה", "חומשי", "תורה", "שנאמר", "חמשה", "גם"]

def words : List String := paragraph2 ++ paragraph3
abbrev stillIsrael (_sinned : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 7).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «rabbi-abba» then decide ((words.drop 14).take 4 = ["אמר", "ר'", "אבא", "היינו"]) else
  if p = «achan» then decide ((words.drop 60).take 1 = ["עכן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «achan» = true ∧
     (words.drop 11).take 3 = ["שחטא", "ישראל", "הוא"]) ∧
    (stillIsrael a = stillIsrael b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (g b : Nat) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «achan» = true ∧
     (words.drop 58).take 7 = ["מלמד", "שעבר", "עכן", "על", "חמשה", "חומשי", "תורה"] ∧
     (words.drop 66).take 2 = ["חמשה", "גם"]) ∧
    (g = 5 → b = 5 → g = b) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AchanFiveGam
