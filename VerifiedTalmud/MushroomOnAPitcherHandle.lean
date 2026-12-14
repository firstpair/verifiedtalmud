import VerifiedTalmud.Catalog
/-! 108a:1. The flags mark that the pot is perforated and that the plant was detached. From a perforated pot he is liable; from an imperforate one exempt. The flags mark that this is how the mushroom grows and that it was uprooted. That is its way of growing, so he is liable. The objector רב אושעיא is left unnamed: the catalog lists רב אושעיא as an alias of the Palestinian Rabbi Oshaya. -/
namespace Talmud.MushroomOnAPitcherHandle
open Catalog

def words : List String := ["פיטרא", "מאונא", "דחצבא", "מיחייב", "משום", "עוקר", "דבר", "מגידולו", "מתיב", "רב", "אושעיא", "התולש", "מעציץ", "נקוב", "חייב", "ושאינו", "נקוב", "פטור", "התם", "לאו", "היינו", "רביתיה", "הכא", "היינו", "רביתיה:"]

abbrev potLiable (perforated detached : Bool) : Bool := perforated && detached
abbrev mushroomLiable (wayItGrows uprooted : Bool) : Bool := wayItGrows && uprooted

theorem textualCase (d : Bool) :
    ((words.drop 11).take 4 = ["התולש", "מעציץ", "נקוב", "חייב"]) ∧
    (potLiable true true = true ∧ potLiable false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u : Bool) :
    ((words.drop 21).take 3 = ["רביתיה", "הכא", "היינו"]) ∧
    (mushroomLiable true true = true ∧ mushroomLiable false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.MushroomOnAPitcherHandle
