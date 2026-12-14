import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29a:17. The flags record whether the reciter has already fulfilled his own obligation and whether the blessing is that over bread or wine. For all other blessings he may discharge others even after fulfilling his own. The same definition. For bread and wine he discharges others only if he has not yet said the blessing himself. -/
namespace Talmud.BlessingAfterFulfilling
open Catalog

def words : List String := ["תני", "אהבה", "בריה", "דר'", "זירא", "כל", "הברכות", "כולן", "אע\"פ", "שיצא", "מוציא", "חוץ", "מברכת", "הלחם", "וברכת", "היין", "שאם", "לא", "יצא", "מוציא", "ואם", "יצא", "אינו", "מוציא"]

abbrev canDischarge (alreadyFulfilled breadOrWine : Bool) := !alreadyFulfilled || !breadOrWine

def inPassage (p : Person) : Bool :=
  if p = «ahava-b-rabbi-zeira» then decide ((words.drop 1).take 4 = ["אהבה", "בריה", "דר'", "זירא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ahava-b-rabbi-zeira» = true ∧
     (words.drop 5).take 6 = ["כל", "הברכות", "כולן", "אע\"פ", "שיצא", "מוציא"]) ∧
    (canDischarge f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f b : Bool) :
    (inPassage «ahava-b-rabbi-zeira» = true ∧
     (words.drop 16).take 8 = ["שאם", "לא", "יצא", "מוציא", "ואם", "יצא", "אינו", "מוציא"]) ∧
    (canDischarge f true = !f ∧ (canDischarge f b = false ↔ f = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.BlessingAfterFulfilling
