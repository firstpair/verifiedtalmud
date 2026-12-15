import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 14a:12–14. Rabbi Zeira and Rav Pappa explain the mishna’s four sin offerings; Rav Adda bar Aḥa teaches five by adding an olive-bulk of piggul. Rabbi Zeira is the catalog’s rav-zera (Hebrew רבי זירא), named here with א״ר. The Sages estimated that the throat holds no more than two olive-bulks; a count of olive-bulks fits one act of eating exactly when it is at most two. -/
namespace Talmud.FiveSinOfferingsWithPiggul
open Catalog

def paragraph12 : List String := ["א\"ר", "זירא", "כגון", "שאכל", "כוליא", "בחלבה", "רב", "פפא", "אמר", "כגון", "דמלייה", "בתמרי"]
def paragraph13 : List String := ["רב", "אדא", "בר", "אחא", "מתני", "ה'", "חטאות", "ומתריץ", "לה", "כגון", "דאכל", "כזית", "פיגול", "ולא", "משני", "כהני", "שינויי", "דקא", "משנינן"]
def paragraph14 : List String := ["ונתני", "שש", "חטאות", "ונוקמה", "כגון", "דאכל", "כזית", "דם", "בחדא", "אכילה", "קא", "מיירי", "בשתי", "אכילות", "לא", "קא", "מיירי", "ושיערו", "חכמים", "דאין", "בית", "הבליעה", "מחזיק", "יותר", "משני", "זיתים:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev teaches (p : Person) : Nat := if p = «rav-adda-b-aha» then 5 else 4
abbrev fits (olives : Nat) : Bool := decide (olives ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav-pappa» then decide ((words.drop 6).take 2 = ["רב", "פפא"]) else
  if p = «rav-adda-b-aha» then decide ((words.drop 12).take 4 = ["רב", "אדא", "בר", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-adda-b-aha» = true ∧
     (words.drop 19).take 6 = ["ומתריץ", "לה", "כגון", "דאכל", "כזית", "פיגול"]) ∧
    (teaches «rav-adda-b-aha» = 5 ∧ teaches «rav-pappa» = 4 ∧ teaches «rav-zera» = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-adda-b-aha» = true ∧
     (words.drop 48).take 9 = ["ושיערו", "חכמים", "דאין", "בית", "הבליעה", "מחזיק", "יותר", "משני", "זיתים:"]) ∧
    (fits n = true ↔ n ≤ 2) := by
  refine ⟨by decide, ?_⟩
  simp [fits]

end Talmud.FiveSinOfferingsWithPiggul
