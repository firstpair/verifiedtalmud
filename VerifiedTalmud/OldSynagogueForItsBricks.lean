import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26b:3. Rav Ḥisda’s rule requires the other synagogue to be built first; the need for materials was not accepted as a ground. Count Rav Pappa and Rav Huna once each. -/
namespace Talmud.OldSynagogueForItsBricks
open Catalog

def words : List String := ["רמי", "בר", "אבא", "הוה", "קא", "בני", "בי", "כנישתא", "הוה", "ההיא", "כנישתא", "עתיקא", "הוה", "בעי", "למיסתריה", "ולאתויי", "ליבני", "וכשורי", "מינה", "ועיולי", "להתם", "יתיב", "וקא", "מיבעיא", "ליה", "הא", "דרב", "חסדא", "דאמר", "רב", "חסדא", "לא", "ליסתור", "בי", "כנישתא", "עד", "דבני", "בי", "כנישתא", "אחריתי", "התם", "משום", "פשיעותא", "כי", "האי", "גוונא", "מאי", "אתא", "לקמיה", "דרב", "פפא", "ואסר", "ליה", "לקמיה", "דרב", "הונא", "ואסר", "ליה"]

abbrev mayDemolish (otherAlreadyBuilt _needsItsMaterials : Bool) := otherAlreadyBuilt

def inPassage (p : Person) : Bool :=
  if p = «rami-b-abba» then decide ((words.drop 0).take 3 = ["רמי", "בר", "אבא"]) else
  if p = «rav-chisda» then decide ((words.drop 26).take 2 = ["דרב", "חסדא"]) else
  if p = «rav-pappa» then decide ((words.drop 49).take 2 = ["דרב", "פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-huna-megillah-26b» then decide ((words.drop 54).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (n : Bool) :
    (participant «rav-huna-megillah-26b» = true) ∧
    ((inPassage «rami-b-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 9 = ["לא", "ליסתור", "בי", "כנישתא", "עד", "דבני", "בי", "כנישתא", "אחריתי"]) ∧
    (mayDemolish false n = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (pappa huna : Nat) :
    (participant «rav-huna-megillah-26b» = true) ∧
    ((inPassage «rami-b-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 48).take 10 = ["לקמיה", "דרב", "פפא", "ואסר", "ליה", "לקמיה", "דרב", "הונא", "ואסר", "ליה"]) ∧
    (pappa = 1 → huna = 1 → pappa + huna = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OldSynagogueForItsBricks
