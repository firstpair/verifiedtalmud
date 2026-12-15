import VerifiedTalmud.Catalog
/-! 61a:17. Although one should not accept it as true, one must be concerned about it. The first flag is evil speech; the second accepting it as true. No: he told them to go and hide themselves, since he had to take the report into account. The first flag is heeding the rumor; the second a risk to their lives. -/
namespace Talmud.TarfonWillNotHideTheGalileans
open Catalog

def words : List String := ["הנהו", "בני", "גלילא", "דנפק", "עלייהו", "קלא", "דקטול", "נפשא", "אתו", "לקמיה", "דרבי", "טרפון", "אמרו", "ליה", "לטמרינן", "מר", "אמר", "להו", "היכי", "נעביד", "אי", "לא", "אטמרינכו", "חזו", "יתייכו", "אטמרינכו", "הא", "אמור", "רבנן", "האי", "לישנא", "בישא", "אע\"ג", "דלקבולי", "לא", "מבעי", "מיחש", "ליה", "מבעי", "זילו", "אתון", "טמרו", "נפשייכו"]

abbrev mustHeed (slander acceptAsTrue : Bool) : Bool := slander && !acceptAsTrue
abbrev hideThem (heedRumor riskToLife : Bool) : Bool := !heedRumor && riskToLife

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 10).take 2 = ["דרבי", "טרפון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 32).take 7 = ["אע\"ג", "דלקבולי", "לא", "מבעי", "מיחש", "ליה", "מבעי"]) ∧
    (mustHeed true false = true ∧ mustHeed s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 39).take 4 = ["זילו", "אתון", "טמרו", "נפשייכו"]) ∧
    (hideThem true r = false ∧ hideThem false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TarfonWillNotHideTheGalileans
