import VerifiedTalmud.Catalog
/-! 11b:3. The incident happened to him and he brought it before Master Shmuel. The first flag says it was his own case, the second that he asked Shmuel. They are unfit forever: no later repair makes them fit. The first flag says they were threaded together, the second that they were later fixed; with the first, the second does not help. -/
namespace Talmud.MattanasFringesUnfitForever
open Catalog

def words : List String := ["איכא", "דאמרי", "אמר", "רב", "מתנה", "בדידי", "הוה", "עובדא", "ואתאי", "לקמיה", "דמר", "שמואל", "ואמר", "לי", "פסולין", "לעולם"]

abbrev firsthand (ownIncident askedMaster : Bool) : Bool := ownIncident && askedMaster
abbrev fitLater (threadedTogether laterFixed : Bool) : Bool := !threadedTogether && laterFixed

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 2).take 3 = ["אמר", "רב", "מתנה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 2 = ["דמר", "שמואל"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 7 = ["בדידי", "הוה", "עובדא", "ואתאי", "לקמיה", "דמר", "שמואל"]) ∧
    (firsthand true true = true ∧ firsthand o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 2 = ["פסולין", "לעולם"]) ∧
    (fitLater true f = false ∧ fitLater false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MattanasFringesUnfitForever
