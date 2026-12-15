import VerifiedTalmud.Catalog
/-! 16a:20–21. The flag marks a separate path for each thunderclap, the number counts the claps. God gave each of many claps its own path, so He does not confuse them, nor Job (איוב) with an enemy (אויב). The first flag marks a mother cruel to her young, the second help sent by Providence. The goat is cruel to her young; left to herself she would not care for them, and the Gemara goes on to tell how God provides. -/
namespace Talmud.ThunderPathsAndTheWildGoat
open Catalog

def paragraph20 : List String := ["(איוב", "לח,", "כה)", "ודרך", "לחזיז", "קולות", "הרבה", "קולות", "בראתי", "בעבים", "וכל", "קול", "וקול", "בראתי", "לו", "שביל", "בפני", "עצמו", "כדי", "שלא", "יהו", "שתי", "קולות", "יוצאות", "משביל", "אחד", "שאלמלי", "שתי", "קולות", "יוצאות", "משביל", "אחד", "מחריבין", "את", "כל", "העולם", "בין", "קול", "לקול", "לא", "נתחלף", "לי", "בין", "איוב", "לאויב", "נתחלף", "לי"]
def paragraph21 : List String := ["(איוב", "לט,", "א)", "הידעת", "עת", "לדת", "יעלי", "סלע", "חולל", "אילות", "תשמור", "יעלה", "זו", "אכזרית", "על", "בניה", "בשעה", "שכורעת"]

def words : List String := paragraph20 ++ paragraph21
abbrev distinguishes (separatePaths : Bool) (claps : Nat) : Bool := separatePaths || claps ≤ 1
abbrev caresForYoung (cruel providenceSends : Bool) : Bool := !cruel || providenceSends

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 43).take 1 = ["איוב"]) else
  false

theorem textualCase  :
    (inPassage «job-of-uz» = true ∧
     (words.drop 10).take 8 = ["וכל", "קול", "וקול", "בראתי", "לו", "שביל", "בפני", "עצמו"]) ∧
    (distinguishes true 1000 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «job-of-uz» = true ∧
     (words.drop 58).take 7 = ["יעלה", "זו", "אכזרית", "על", "בניה", "בשעה", "שכורעת"]) ∧
    (caresForYoung true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThunderPathsAndTheWildGoat
