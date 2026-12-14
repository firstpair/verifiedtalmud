import VerifiedTalmud.Catalog
/-! 117a:9–10. The flags mark a communal offering and Rabbi Yehuda’s view. For Rabbi Yehuda (bar Il’ai) whatever the public or an individual offered in the wilderness was offered at Gilgal; the Rabbis say this only of communal offerings. Only burnt offerings and peace offerings, two kinds. Rabbi Shimon, the Tanna of the Mishnah, taken as Rabbi Shimon bar Yoḥai, restricts even the public to Paschal offerings and fixed offerings. -/
namespace Talmud.OfferingsInTheTentAtGilgal
open Catalog

def paragraph9 : List String := ["ר'", "יהודה", "אומר", "כל", "שהצבור", "והיחיד", "מקריבין", "באהל", "מועד", "שבמדבר", "מקריבין", "באהל", "מועד", "שבגלגל", "מה", "בין", "אהל", "מועד", "שבמדבר", "לבין", "אהל", "מועד", "שבגלגל", "אהל", "מועד", "שבמדבר", "לא", "היו", "במות", "מותרות", "אהל", "מועד", "שבגלגל", "היו", "הבמות", "מותרות", "ובמתו", "שבראש", "גגו", "לא", "היה", "מקריב", "עליה", "אלא", "עולה", "ושלמים"]
def paragraph10 : List String := ["וחכ\"א", "כל", "שהצבור", "מקריבין", "באהל", "מועד", "שבמדבר", "מקריבין", "באהל", "מועד", "שבגלגל", "וכאן", "וכאן", "לא", "קרבו", "יחיד", "אלא", "עולה", "ושלמים", "בלבד", "ר'", "שמעון", "אומר", "אף", "צבור", "לא", "הקריבו", "אלא", "פסחים"]

def words : List String := paragraph9 ++ paragraph10
abbrev sameAsDesert (communal yehudaView : Bool) := communal || yehudaView
abbrev individualOfferings (burnt peace : Nat) : Nat := burnt + peace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["ר'", "יהודה", "אומר", "כל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 66).take 4 = ["ר'", "שמעון", "אומר", "אף"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["כל", "שהצבור", "והיחיד", "מקריבין", "באהל", "מועד", "שבמדבר"]) ∧
    (sameAsDesert c true = true ∧ sameAsDesert c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 7 = ["לא", "קרבו", "יחיד", "אלא", "עולה", "ושלמים", "בלבד"]) ∧
    (individualOfferings 1 1 = 2 ∧ individualOfferings a b = b + a) := by
  refine ⟨by decide, ?_⟩
  unfold individualOfferings
  omega

end Talmud.OfferingsInTheTentAtGilgal
