import VerifiedTalmud.Catalog
/-! 110b:1–3. Contrast Rabbi Hanina’s initial possession premise with Rabbi Yohanan’s treatment of land destined for collection. Within each case the underlying action is fixed. Model recovery on the disputed supplementary claim as requiring proof from the claimant. -/
namespace Talmud.TheOrphansAndTheTreeAnalogy
open Catalog

def paragraph1 : List String := ["סבר", "רבי", "חנינא", "למימר", "ארעא", "בחזקת", "יתמי", "קיימא", "ועל", "בעל", "חוב", "להביא", "ראיה", "אמר", "להו", "ההוא", "סבא", "הכי", "א\"ר", "יוחנן", "על", "היתומים", "להביא", "ראיה", "מאי", "טעמא", "ארעא", "כיון", "דלגוביינא", "קיימא", "כמאן", "דגביא", "דמיא", "ועל", "היתומין", "להביא", "ראיה"]
def paragraph2 : List String := ["אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "ספק", "זה", "קדם", "וספק", "זה", "קדם", "קוצץ", "ואינו", "נותן", "דמים"]
def paragraph3 : List String := ["אלמא", "כיון", "דלמיקץ", "קיימא", "אמרינן", "ליה", "אייתי", "ראיה", "ושקול", "הכא", "נמי", "האי", "שטרא", "כיון", "דלגוביינא", "קיימא", "כמאן", "דגביא", "דמיא", "ועל", "היתומים", "להביא", "ראיה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Party where | heirs | creditor deriving DecidableEq
abbrev mustProve (treatedCollected : Bool) : Party := if treatedCollected then .heirs else .creditor
abbrev recover (fixed proof : Bool) := fixed && proof

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["סבר", "רבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «abaye» then decide ((words.drop 37).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 9 = ["ארעא", "בחזקת", "יתמי", "קיימא", "ועל", "בעל", "חוב", "להביא", "ראיה"] ∧
     (words.drop 20).take 4 = ["על", "היתומים", "להביא", "ראיה"] ∧
     (words.drop 30).take 3 = ["כמאן", "דגביא", "דמיא"]) ∧
    (mustProve false = .creditor ∧ mustProve true = .heirs) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 43).take 10 = ["ספק", "זה", "קדם", "וספק", "זה", "קדם", "קוצץ", "ואינו", "נותן", "דמים"] ∧
     (words.drop 54).take 8 = ["כיון", "דלמיקץ", "קיימא", "אמרינן", "ליה", "אייתי", "ראיה", "ושקול"] ∧
     (words.drop 64).take 5 = ["האי", "שטרא", "כיון", "דלגוביינא", "קיימא"]) ∧
    (recover true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheOrphansAndTheTreeAnalogy
