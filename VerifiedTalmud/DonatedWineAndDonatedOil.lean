import VerifiedTalmud.Catalog
/-! 74b:5–6. The first flag says the ruling follows Shmuel’s view that donated wine is sprinkled on the fires, the second that the wine was donated. The mishna teaches that libations go to the drainpipes, against Shmuel. The first flag says oil was donated, the second that a handful was taken from it. Shmuel rules the handful is burned and the remainder eaten by priests. -/
namespace Talmud.DonatedWineAndDonatedOil
open Catalog

def paragraph5 : List String := ["ומאי", "בזו", "לאפוקי", "מדשמואל", "דאמר", "שמואל", "המתנדב", "יין", "מביאו", "ומזלפו", "על", "גבי", "אישים", "קמ\"ל", "דלשיתין", "אזלי"]
def paragraph6 : List String := ["מסייע", "ליה", "לשמואל", "דאמר", "שמואל", "המתנדב", "שמן", "קומצו", "ושיריו", "נאכלין:"]

def words : List String := paragraph5 ++ paragraph6
abbrev wineOnTheFire (followsShmuel donatedWine : Bool) : Bool := followsShmuel && donatedWine
abbrev remainderEaten (oilDonation handfulTaken : Bool) : Bool := oilDonation && handfulTaken

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 4 = ["דאמר", "שמואל", "המתנדב", "יין"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 2 = ["דלשיתין", "אזלי"]) ∧
    (wineOnTheFire false w = false ∧ wineOnTheFire true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 5 = ["המתנדב", "שמן", "קומצו", "ושיריו", "נאכלין:"]) ∧
    (remainderEaten true true = true ∧ remainderEaten o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DonatedWineAndDonatedOil
