import VerifiedTalmud.Catalog
/-! 14a:2–3. Anything with a root has the Sabbatical Year, anything without one does not; so Rav Safra, and Ravin citing Rabbi Elazar, explain it as the fruit of the cedar. The flag marks a rooted plant. Rabba bar bar Ḥana citing Rabbi Yoḥanan: white figs. -/
namespace Talmud.RootedPlantsAndTheSeventhYear
open Catalog

def paragraph2 : List String := ["והתנן", "זה", "הכלל", "כל", "שיש", "לו", "עיקר", "יש", "לו", "שביעית", "וכל", "שאין", "לו", "עיקר", "אין", "לו", "שביעית", "אלא", "אמר", "רב", "ספרא", "פירי", "דארזא", "וכן", "כי", "אתא", "רבין", "א\"ר", "אלעזר", "פירי", "דארזא:"]
def paragraph3 : List String := ["בנות", "שוח:", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "תאיני", "חיוראתא:", "ופטוטרות:", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "בפטוטרותיהן", "שנו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev shviit (hasRoot : Bool) : Bool := hasRoot
abbrev citedBy (p : Person) : Option Person := if p = «rabbah-bar-bar-chanah» then some «rabbi-yochanan-b-napacha» else if p = «ravin» then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 18).take 3 = ["אמר", "רב", "ספרא"]) else
  if p = «ravin» then decide ((words.drop 24).take 3 = ["כי", "אתא", "רבין"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 28).take 2 = ["אלעזר", "פירי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 33).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["כל", "שיש", "לו", "עיקר", "יש", "לו", "שביעית"]) ∧
    (shviit true = true ∧ shviit false = false ∧ citedBy «ravin» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 4 = ["אמר", "רבי", "יוחנן", "תאיני"]) ∧
    (citedBy «rabbah-bar-bar-chanah» = some «rabbi-yochanan-b-napacha» ∧ citedBy «rav-safra» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RootedPlantsAndTheSeventhYear
