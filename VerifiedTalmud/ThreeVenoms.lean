import VerifiedTalmud.Catalog
/-! 30b:5. Code depth in the liquid as two for sinking, one for spreading through it and zero for floating. The source of Rav Safra’s report, Rabbi Yehoshua of the South, has no catalog entry. Count the fish, the snake and the pig once each. -/
namespace Talmud.ThreeVenoms
open Catalog

def words : List String := ["אמר", "רב", "ספרא", "משום", "ר'", "יהושע", "דרומא", "שלשה", "מיני", "ארס", "הן", "של", "בחור", "שוקע", "של", "בינוני", "מפעפע", "ושל", "זקן", "צף", "למימרא", "דכמה", "דקשיש", "כחוש", "חיליה", "והתניא", "שלשה", "כל", "זמן", "שמזקינין", "גבורה", "מתוספת", "בהן", "אלו", "הן", "דג", "נחש", "וחזיר", "כח", "אוסופי", "הוא", "דקא", "מוסיף", "זיהריה", "קליש"]

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 1 = ["ספרא"]) else
  false

theorem textualCase (young mid old : Nat) :
    (inPassage «rav-safra» = true ∧
     (words.drop 7).take 13 = ["שלשה", "מיני", "ארס", "הן", "של", "בחור", "שוקע", "של", "בינוני", "מפעפע", "ושל", "זקן", "צף"]) ∧
    (young = 2 → mid = 1 → old = 0 → old < mid ∧ mid < young) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (fish snake pig : Nat) :
    (inPassage «rav-safra» = true ∧
     (words.drop 26).take 7 = ["שלשה", "כל", "זמן", "שמזקינין", "גבורה", "מתוספת", "בהן"]) ∧
    (fish = 1 → snake = 1 → pig = 1 → fish + snake + pig = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeVenoms
