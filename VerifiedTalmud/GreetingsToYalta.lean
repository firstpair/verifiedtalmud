import VerifiedTalmud.Catalog
/-! 70a:17. A woman’s voice is nakedness. The flags mark hearing her voice and sending through a messenger. Rav Naḥman and Rav Yehuda are not named in the Hebrew of this paragraph. A messenger avoids hearing her voice. Rav Yehuda answers with a further saying of Shmuel, which the next paragraph gives. -/
namespace Talmud.GreetingsToYalta
open Catalog

def words : List String := ["נשדר", "ליה", "מר", "שלמא", "לילתא", "א\"ל", "הכי", "אמר", "שמואל", "קול", "באשה", "ערוה", "אפשר", "ע\"י", "שליח", "א\"ל", "הכי", "אמר", "שמואל"]

abbrev nakednessConcern (hearsHerVoice viaMessenger : Bool) := hearsHerVoice && !viaMessenger

def inPassage (p : Person) : Bool :=
  if p = «yalta» then decide ((words.drop 2).take 3 = ["מר", "שלמא", "לילתא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["הכי", "אמר", "שמואל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «yalta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 3 = ["קול", "באשה", "ערוה"]) ∧
    (nakednessConcern true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (v : Bool) :
    (inPassage «yalta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 3 = ["אפשר", "ע\"י", "שליח"]) ∧
    (nakednessConcern v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GreetingsToYalta
