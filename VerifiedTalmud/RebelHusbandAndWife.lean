import VerifiedTalmud.Catalog
/-! 64b:2. A true flag is the husband. The answer says his inclination shows outwardly and hers inwardly. Only the second answer is modeled. The first answer appeals to who hires whom. -/
namespace Talmud.RebelHusbandAndWife
open Catalog

def words : List String := ["אמר", "ליה", "ר'", "חייא", "בר", "יוסף", "לשמואל", "מה", "בין", "מורד", "למורדת", "אמר", "ליה", "צא", "ולמד", "משוק", "של", "זונות", "מי", "שוכר", "את", "מי", "דבר", "אחר", "זה", "יצרו", "מבחוץ", "וזו", "יצרה", "מבפנים:"]

abbrev outward (husband : Bool) := husband

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 3).take 3 = ["חייא", "בר", "יוסף"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["לשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 4 = ["מה", "בין", "מורד", "למורדת"]) ∧
    (outward true = true ∧ outward false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["זה", "יצרו", "מבחוץ", "וזו", "יצרה", "מבפנים:"]) ∧
    (outward a ≠ outward b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RebelHusbandAndWife
