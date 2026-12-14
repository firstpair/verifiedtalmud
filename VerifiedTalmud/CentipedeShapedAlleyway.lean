import VerifiedTalmud.Catalog
/-! 8b:4–6. The number counts side alleyways on one side; the flag selects Abaye’s view. Abaye requires one door-frame form for the large alleyway; the side alleys are then permitted with a post or crossbeam. Rava, who rejects Abaye’s view as following Shmuel against the practice in Nehardea that followed Rav, requires a door-frame form for every side alley on one side; the other side is permitted with a post or crossbeam. -/
namespace Talmud.CentipedeShapedAlleyway
open Catalog

def paragraph4 : List String := ["איתמר", "מבוי", "העשוי", "כנדל", "אמר", "אביי", "עושה", "צורת", "הפתח", "לגדול", "והנך", "כולהו", "מישתרו", "בלחי", "וקורה"]
def paragraph5 : List String := ["א\"ל", "רבא", "כמאן", "כשמואל", "דאמר", "תורתו", "כסתום", "למה", "ליה", "צורת", "הפתח", "ועוד", "הא", "ההוא", "מבוי", "עקום", "דהוה", "בנהרדעא", "וחשו", "לה", "לדרב"]
def paragraph6 : List String := ["אלא", "אמר", "רבא", "עושה", "צורת", "הפתח", "לכולהו", "להאי", "גיסא", "ואידך", "גיסא", "מישתרו", "בלחי", "וקורה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev doorForms (branchesOneSide : Nat) (abayeView : Bool) : Nat := if abayeView then 1 else branchesOneSide

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 16).take 2 = ["רבא", "כמאן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["כשמואל"]) else
  if p = «rav» then decide ((words.drop 35).take 1 = ["לדרב"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 4).take 6 = ["אמר", "אביי", "עושה", "צורת", "הפתח", "לגדול"]) ∧
    (doorForms n true = 1) := by
  refine ⟨by decide, ?_⟩
  simp [doorForms]

theorem consequence (n : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 39).take 6 = ["עושה", "צורת", "הפתח", "לכולהו", "להאי", "גיסא"]) ∧
    (doorForms n false = n) := by
  refine ⟨by decide, ?_⟩
  simp [doorForms]

end Talmud.CentipedeShapedAlleyway
