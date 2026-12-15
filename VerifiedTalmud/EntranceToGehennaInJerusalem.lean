import VerifiedTalmud.Catalog
/-! 19a:13–14. Jonah cried from the belly of the netherworld while in the sea. The flags mark a place in the sea and one in Jerusalem. The school of Rabbi Yishmael reads “whose fire is in Zion” as Gehenna and “whose furnace is in Jerusalem” as its entrance. -/
namespace Talmud.EntranceToGehennaInJerusalem
open Catalog

def paragraph13 : List String := ["בים", "דכתיב", "(יונה", "ב,", "ג)", "מבטן", "שאול", "שועתי", "שמעת", "קולי"]
def paragraph14 : List String := ["בירושלים", "דכתיב", "(ישעיהו", "לא,", "ט)", "נאם", "ה'", "אשר", "אור", "לו", "בציון", "ותנור", "לו", "בירושלים", "ותנא", "דבי", "רבי", "ישמעאל", "אשר", "אור", "לו", "בציון", "זו", "גיהנם", "ותנור", "לו", "בירושלים", "זו", "פתחה", "של", "גיהנם"]

def words : List String := paragraph13 ++ paragraph14
abbrev isEntrance (inSea inJerusalem : Bool) : Bool := inSea || inJerusalem
abbrev school : Person := «rabbi-yishmael-b-elisha»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 26).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 3 = ["מבטן", "שאול", "שועתי"]) ∧
    (isEntrance true false = true ∧ isEntrance false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 34).take 7 = ["ותנור", "לו", "בירושלים", "זו", "פתחה", "של", "גיהנם"]) ∧
    (school = «rabbi-yishmael-b-elisha» ∧ isEntrance false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EntranceToGehennaInJerusalem
