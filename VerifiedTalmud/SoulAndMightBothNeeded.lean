import VerifiedTalmud.Catalog
/-! 82a:10–13. The first input marks a person who values his body above his money. Each kind of person is addressed only if the phrase for what he values most is written. The verse compares the murderer and the betrothed young woman, and each case teaches the other. -/
namespace Talmud.SoulAndMightBothNeeded
open Catalog

def paragraph10 : List String := ["ע\"ז", "מנלן", "דתניא", "ר\"א", "אומר", "אם", "נאמר", "(דברים", "ו,", "ה)", "בכל", "נפשך", "למה", "נאמר", "(דברים", "ו,", "ה)", "בכל", "מאדך", "ואם", "נאמר", "בכל", "מאדך", "למה", "נאמר", "בכל", "נפשך"]
def paragraph11 : List String := ["אם", "יש", "לך", "אדם", "שגופו", "חביב", "עליו", "מממונו", "לכך", "נאמר", "בכל", "נפשך", "ואם", "יש", "לך", "אדם", "שממונו", "חביב", "עליו", "מגופו", "לכך", "נאמר", "ובכל", "מאדך"]
def paragraph12 : List String := ["גילוי", "עריות", "ושפיכת", "דמים", "מנא", "לן", "דתניא", "רבי", "אומר", "(דברים", "כב,", "כו)", "כי", "כאשר", "יקום", "איש", "על", "רעהו", "ורצחו", "נפש", "כן", "הדבר", "הזה", "וכי", "מה", "ענין", "למדנו", "מרוצח", "לנערה", "המאורסה"]
def paragraph13 : List String := ["אלא", "ה\"ז", "בא", "ללמד", "ונמצא", "למד", "מה", "נערה", "המאורסה", "ניתן", "להצילה", "בנפשו", "אף", "רוצח", "(כו')", "מה", "רוצח", "יהרג", "ואל", "יעבור", "אף", "נערה", "המאורסה", "יהרג", "ואל", "יעבור"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev addressed (bodyDearer soulStated mightStated : Bool) := if bodyDearer then soulStated else mightStated
abbrev yieldsLife (murder betrothedMaiden : Bool) := murder || betrothedMaiden

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 58).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (s m : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 12 = ["אם", "יש", "לך", "אדם", "שגופו", "חביב", "עליו", "מממונו", "לכך", "נאמר", "בכל", "נפשך"]) ∧
    ((addressed true s m = true ∧ addressed false s m = true) ↔ s = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (u b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 96).take 11 = ["מה", "רוצח", "יהרג", "ואל", "יעבור", "אף", "נערה", "המאורסה", "יהרג", "ואל", "יעבור"]) ∧
    (yieldsLife u b = false ↔ u = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

end Talmud.SoulAndMightBothNeeded
