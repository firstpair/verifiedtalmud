import VerifiedTalmud.Catalog
/-! 69b:4–6. First flag: it counts as “from your dwellings”; second: it grew outside the Land. The verse excludes wheat from abroad; on one view cloud wheat is fine, on the other “dwellings” is strict. Three parasangs; the height was a kizba. Adi the Arab (עדי טייעא) has no catalog entry and is left unnamed. -/
namespace Talmud.WheatFromTheClouds
open Catalog

def paragraph4 : List String := ["בעי", "ר'", "זירא", "חיטין", "שירדו", "בעבים", "מהו", "למאי", "אי", "למנחות", "אמאי", "לא", "אלא", "לשתי", "הלחם", "מאי"]
def paragraph5 : List String := ["ממושבותיכם", "אמר", "רחמנא", "לאפוקי", "דחוצה", "לארץ", "דלא", "אבל", "דעבים", "שפיר", "דמי", "או", "דלמא", "ממושבותיכם", "דווקא", "ואפילו", "דעבים", "נמי", "לא"]
def paragraph6 : List String := ["ומי", "איכא", "כי", "האי", "גוונא", "אין", "כדעדי", "טייעא", "נחיתא", "ליה", "רום", "כיזבא", "חיטי", "בתלתא", "פרסי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev fitForLoaves (fromDwellings fromAbroad : Bool) : Bool := fromDwellings && !fromAbroad
abbrev spanParasangs : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 19).take 8 = ["לאפוקי", "דחוצה", "לארץ", "דלא", "אבל", "דעבים", "שפיר", "דמי"]) ∧
    (fitForLoaves true false = true ∧ fitForLoaves d true = false ∧ fitForLoaves false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 43).take 7 = ["נחיתא", "ליה", "רום", "כיזבא", "חיטי", "בתלתא", "פרסי"]) ∧
    (spanParasangs = 3 ∧ (spanParasangs * 4 = m → m = 12)) := by
  refine ⟨by decide, ?_⟩
  unfold spanParasangs
  omega

end Talmud.WheatFromTheClouds
