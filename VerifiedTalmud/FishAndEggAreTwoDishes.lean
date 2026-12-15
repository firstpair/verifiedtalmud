import VerifiedTalmud.Catalog
/-! 15b:1–2. The first flag marks cooking for Shabbat, the second an eiruv tavshilin prepared on the Festival eve. With the eiruv he may rely on it and cook. The flag marks Beit Shammai, who require two dishes; Beit Hillel require one. A fish and its egg count as two, so they suffice for both. -/
namespace Talmud.FishAndEggAreTwoDishes
open Catalog

def paragraph1 : List String := ["מתני׳", "יום", "טוב", "שחל", "להיות", "ערב", "שבת", "לא", "יבשל", "בתחלה", "מיום", "טוב", "לשבת", "אבל", "מבשל", "הוא", "ליום", "טוב", "ואם", "הותיר", "הותיר", "לשבת", "ועושה", "תבשיל", "מערב", "יום", "טוב", "וסומך", "עליו", "לשבת"]
def paragraph2 : List String := ["בית", "שמאי", "אומרים", "שני", "תבשילין", "ובית", "הלל", "אומרים", "תבשיל", "אחד", "ושוין", "בדג", "וביצה", "שעליו", "שהן", "שני", "תבשילין"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayCook (forShabbat hasEruv : Bool) : Bool := !forShabbat || hasEruv
abbrev dishesSuffice (shammai : Bool) (dishes : Nat) : Bool := decide (dishes ≥ (if shammai then 2 else 1))

theorem textualCase (s : Bool) :
    ((words.drop 27).take 3 = ["וסומך", "עליו", "לשבת"]) ∧
    (mayCook s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 40).take 7 = ["ושוין", "בדג", "וביצה", "שעליו", "שהן", "שני", "תבשילין"]) ∧
    (dishesSuffice s 2 = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FishAndEggAreTwoDishes
