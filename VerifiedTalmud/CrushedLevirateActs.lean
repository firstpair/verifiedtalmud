import VerifiedTalmud.Catalog
/-! 79b:13–14. The flag says whether they cohabited; then they acquire the widow. Deuteronomy 23:2 forbids it, so Rabba infers the women are within the congregation. -/
namespace Talmud.CrushedLevirateActs
open Catalog

def paragraph13 : List String := ["מתיב", "רבה", "פצוע", "דכא", "וכרות", "שפכה", "סריס", "אדם", "והזקן", "או", "חולצין", "או", "מייבמין", "כיצד", "מתו", "ולהם", "נשים", "ולהם", "אחין", "ועמדו", "אחין", "ועשו", "מאמר", "בנשותיהן", "ונתנו", "גט", "או", "שחלצו", "מה", "שעשו", "עשו", "ואם", "בעלו", "קנו"]
def paragraph14 : List String := ["מתו", "אחין", "ועמדו", "הן", "ועשו", "מאמר", "בנשותיהן", "ונתנו", "גט", "או", "חלצו", "מה", "שעשו", "עשו", "ואם", "בעלו", "קנו", "ואסור", "לקיימן", "משום", "שנאמר", "(דברים", "כג,", "ב)", "לא", "יבא", "פצוע", "דכא", "וכרות", "שפכה", "בקהל", "ה'", "אלמא", "בקהל", "עסקינן"]

def words : List String := paragraph13 ++ paragraph14
abbrev acquires2351 (cohabited : Bool) : Bool := cohabited
abbrev mayKeep2351 (impaired : Bool) : Bool := !impaired

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["מתיב", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 28).take 6 = ["מה", "שעשו", "עשו", "ואם", "בעלו", "קנו"]) ∧
    (acquires2351 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 51).take 4 = ["ואסור", "לקיימן", "משום", "שנאמר"]) ∧
    (mayKeep2351 true = false ∧ mayKeep2351 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrushedLevirateActs
