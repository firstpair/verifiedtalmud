import VerifiedTalmud.Catalog
/-! 97a:5. The first flag marks that the vessel is used again for cooking the next day, the second the end of the Festival. Rabba bar Avuh says each day’s cooking purges the vessel of the previous day’s taste, so it need not be scoured daily. The first flag marks daily scouring, the second cooking again the next day. Following Rabba bar Avuh, the next cooking already purges, so no leftover taste is eaten even without scouring, as Rabbi Tarfon’s ruling requires. -/
namespace Talmud.EachDayPurgesThePrevious
open Catalog

def words : List String := ["אלא", "כדר\"נ", "אמר", "רבה", "בר", "אבוה", "דאמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "כל", "יום", "ויום", "נעשה", "גיעול", "לחבירו:"]

abbrev purged (nextCooking festivalEnd : Bool) : Bool := nextCooking || festivalEnd
abbrev eatsLeftover (dailyScour nextCooking : Bool) : Bool := !(dailyScour || purged nextCooking false)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 2).take 4 = ["אמר", "רבה", "בר", "אבוה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 12).take 6 = ["כל", "יום", "ויום", "נעשה", "גיעול", "לחבירו:"]) ∧
    (purged true e = true ∧ purged false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 2).take 4 = ["אמר", "רבה", "בר", "אבוה"]) ∧
    (eatsLeftover false true = false ∧ eatsLeftover true n = false ∧ eatsLeftover false false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.EachDayPurgesThePrevious
