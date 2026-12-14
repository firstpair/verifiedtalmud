import VerifiedTalmud.Catalog
/-! 57a:7. The first flag says strong men took the trunks by force, the second that the owners acted. The owners consecrated them only because they were being seized. Abba Shaul gives the seizure as the reason; without it the consecration does not follow. -/
namespace Talmud.SycamoreTrunksOfJerichoConsecrated
open Catalog

def words : List String := ["תנא", "אבא", "שאול", "אומר", "קורות", "של", "שקמה", "היו", "ביריחו", "והיו", "בעלי", "זרועות", "נוטלין", "אותן", "בזרוע", "עמדו", "בעלים", "והקדישום", "לשמים"]

abbrev consecrated (takenByForce ownersAct : Bool) : Bool := takenByForce && ownersAct

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 3 = ["אבא", "שאול", "אומר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 4).take 11 = ["קורות", "של", "שקמה", "היו", "ביריחו", "והיו", "בעלי", "זרועות", "נוטלין", "אותן", "בזרוע"]) ∧
    (consecrated true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 15).take 4 = ["עמדו", "בעלים", "והקדישום", "לשמים"]) ∧
    (consecrated false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SycamoreTrunksOfJerichoConsecrated
