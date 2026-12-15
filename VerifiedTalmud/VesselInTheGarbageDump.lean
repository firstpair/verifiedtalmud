import VerifiedTalmud.Catalog
/-! 25b:13. The flags mark a small vessel, a dump that is cleared, and Rav Zevid’s reading (false here). For Rav Pappa the ruling depends on whether the dump is cleared. Same flags. For Rav Zevid the ruling depends on the vessel: small vessels are routinely swept into a dump, so knives and forks must be proclaimed and large vessels need not. -/
namespace Talmud.VesselInTheGarbageDump
open Catalog

def words : List String := ["בשלמא", "לרב", "פפא", "היינו", "דקתני", "שכן", "דרך", "אשפה", "לפנות", "אלא", "לרב", "זביד", "מאי", "שכן", "דרך", "אשפה", "לפנות", "שכן", "דרך", "אשפה", "לפנות", "לה", "כלים", "קטנים:"]

abbrev mustProclaim (smallVessel dumpCleared zevid : Bool) : Bool := if zevid then smallVessel else dumpCleared

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["בשלמא", "לרב", "פפא"]) else
  if p = «rav-zevid» then decide ((words.drop 9).take 3 = ["אלא", "לרב", "זביד"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 0).take 9 = ["בשלמא", "לרב", "פפא", "היינו", "דקתני", "שכן", "דרך", "אשפה", "לפנות"]) ∧
    (mustProclaim s true false = true ∧ mustProclaim s false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 17).take 6 = ["שכן", "דרך", "אשפה", "לפנות", "לה", "כלים"]) ∧
    (mustProclaim true d true = true ∧ mustProclaim false d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.VesselInTheGarbageDump
