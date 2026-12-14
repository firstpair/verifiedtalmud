import VerifiedTalmud.Catalog
/-! 25a:16–18. The first flag marks a coffin passing from place to place, the second that the skeleton is still intact. Rav Huna’s skeleton was intact, so those who went out acted on the baraita that one stands in a row. Rabbi Ila and Rabbi Ḥanina, who differed, are not modeled because the catalog has several of each name. One baraita speaks of a coffin with the skeleton intact, the other of one without. -/
namespace Talmud.CoffinOfRavHunaPassing
open Catalog

def paragraph16 : List String := ["אמרו", "(ליה)", "ארונו", "בא", "ר'", "אמי", "ור'", "אסי", "נפוק", "ר'", "אילא", "ור'", "חנינא", "לא", "נפוק", "איכא", "דאמרי", "רבי", "אילא", "נפק", "ר'", "חנינא", "לא", "נפק"]
def paragraph17 : List String := ["דנפק", "מאי", "טעמיה", "דתניא", "ארון", "העובר", "ממקום", "למקום", "עומדים", "עליו", "בשורה", "ואומרים", "עליו", "ברכת", "אבלים", "ותנחומי", "אבלים", "דלא", "נפק", "מאי", "טעמא", "דתניא", "ארון", "העובר", "ממקום", "למקום", "אין", "עומדין", "עליו", "בשורה", "ואין", "אומרים", "עליו", "ברכת", "אבלים", "ותנחומי", "אבלים"]
def paragraph18 : List String := ["קשיין", "אהדדי", "לא", "קשיא", "כאן", "ששלדו", "קיימת", "כאן", "בשאין", "שלדו", "קיימת", "ורב", "הונא", "שלדו", "קיימת", "הוה", "דלא", "נפק", "לא", "סיימוה", "קמיה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev standInRow (coffinPassing skeletonIntact : Bool) := coffinPassing && skeletonIntact

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 4).take 3 = ["ר'", "אמי", "ור'"]) else
  if p = «rabbi-assi» then decide ((words.drop 6).take 3 = ["ור'", "אסי", "נפוק"]) else
  if p = «rav-huna» then decide ((words.drop 72).take 3 = ["ורב", "הונא", "שלדו"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 5 = ["ר'", "אמי", "ור'", "אסי", "נפוק"]) ∧
    (standInRow true true = true ∧ (standInRow c s = true ↔ (c = true ∧ s = true))) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 65).take 7 = ["כאן", "ששלדו", "קיימת", "כאן", "בשאין", "שלדו", "קיימת"]) ∧
    (standInRow true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CoffinOfRavHunaPassing
