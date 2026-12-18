import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 37a:15. Within Rabbi Yehuda’s report compare Rabban Gamliel with the Rabbis. The second flag distinguishes the seven-species fruit or unbaked grain of 37b:1 from rice or millet bread. For rice or millet bread neither position requires all three blessings. Ordinary grain bread is outside the comparison. -/
namespace Talmud.SevenSpeciesInHisName
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "משמו", "כל", "שהוא", "משבעת", "המינים"]

abbrev threeBlessings (gamlielView listedFood : Bool) : Bool := gamlielView && listedFood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

def attribution14 : List String := ["ומעשה", "ברבן", "גמליאל", "והזקנים", "שהיו", "מסובין", "בעלייה", "ביריחו", "והביאו", "לפניהם", "כותבות", "ואכלו", "ונתן", "רבן", "גמליאל", "רשות", "לר'", "עקיבא", "לברך", "קפץ", "וברך", "רבי", "עקיבא", "ברכה", "אחת", "מעין", "שלש", "אמר", "ליה", "רבן", "גמליאל", "עקיבא", "עד", "מתי", "אתה", "מכניס", "ראשך", "בין", "המחלוקת", "א\"ל", "רבינו", "אע\"פ", "שאתה", "אומר", "כן", "וחבריך", "אומרים", "כן", "למדתנו", "רבינו", "יחיד", "ורבים", "הלכה", "כרבים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution14.drop 21).take 2 = ["רבי", "עקיבא"]) else
  if p = «rabban-gamliel» then decide ((attribution14.drop 12).take 3 = ["ונתן", "רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (participant «rabbi-akiva» = true ∧
     participant «rabban-gamliel» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["כל", "שהוא", "משבעת", "המינים"]) ∧
    (threeBlessings true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (participant «rabbi-akiva» = true ∧
     participant «rabban-gamliel» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["רבי", "יהודה", "אומר", "משמו"]) ∧
    (threeBlessings y false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SevenSpeciesInHisName
