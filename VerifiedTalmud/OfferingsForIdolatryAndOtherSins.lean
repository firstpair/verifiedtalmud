import VerifiedTalmud.Catalog
/-! 9a:1–2. An individual a ewe or she-goat, a prince a goat, the anointed priest and the court a bull. An individual, a prince and the anointed priest all bring a she-goat; the community brings a bull for a burnt offering and a goat for a sin offering. -/
namespace Talmud.OfferingsForIdolatryAndOtherSins
open Catalog

def paragraph1 : List String := ["ולא", "בעבודת", "כוכבים", "אלא", "על", "דבר", "שחייבין", "על", "זדונו", "כרת", "ושגגתו", "חטאת", "ותנן", "נמי", "כל", "מצוה", "שבתורה", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "יחיד", "מביא", "כשבה", "או", "שעירה", "נשיא", "מביא", "שעיר", "משיח", "וב\"ד", "מביאין", "פר"]
def paragraph2 : List String := ["ובעבודת", "כוכבים", "יחיד", "נשיא", "ומשיח", "מביאין", "שעירה", "צבור", "מביאים", "פר", "ושעיר", "פר", "לעולה", "ושעיר", "לחטאת", "מה\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev offering (idolatry : Bool) (who : String) : String := if idolatry then (if who = "community" then "bull and goat" else "she-goat") else (if who = "individual" then "ewe or she-goat" else if who = "prince" then "goat" else "bull")

theorem textualCase  :
    ((words.drop 29).take 3 = ["נשיא", "מביא", "שעיר"]) ∧
    (offering false "prince" = "goat" ∧ offering false "anointed" = "bull" ∧ offering false "individual" = "ewe or she-goat") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 4 = ["צבור", "מביאים", "פר", "ושעיר"]) ∧
    (offering true "anointed" = "she-goat" ∧ offering true "prince" = offering true "individual" ∧ offering true "community" = "bull and goat") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferingsForIdolatryAndOtherSins
