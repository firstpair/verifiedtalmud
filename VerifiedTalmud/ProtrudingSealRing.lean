import VerifiedTalmud.Catalog
/-! 24b:9–10. A true flag marks a protruding seal, which may not be worn. The teaching gives opposite rulings for a protruding and a sunken seal. -/
namespace Talmud.ProtrudingSealRing
open Catalog

def paragraph9 : List String := ["שאני", "ר\"ג", "דאחרים", "עשו", "לו", "והא", "רב", "יהודה", "דאחרים", "עשו", "לו", "וא\"ל", "שמואל", "לרב", "יהודה", "שיננא", "סמי", "עיניה", "דדין"]
def paragraph10 : List String := ["התם", "חותמו", "בולט", "הוה", "ומשום", "חשדא", "כדתניא", "טבעת", "חותמו", "בולט", "אסור", "להניחה", "ומותר", "לחתום", "בה", "חותמו", "שוקע", "מותר", "להניחה", "ואסור", "לחתום", "בה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayWear (protruding : Bool) := !protruding
abbrev maySeal (protruding : Bool) := protruding

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 3 = ["רב", "יהודה", "דאחרים"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 3 = ["שמואל", "לרב", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 3 = ["סמי", "עיניה", "דדין"]) ∧
    (mayWear p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 7 = ["חותמו", "בולט", "אסור", "להניחה", "ומותר", "לחתום", "בה"]) ∧
    (mayWear p ≠ maySeal p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ProtrudingSealRing
