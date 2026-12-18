import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:11. Nebuchadnezzar casts Hananiah, Mishael and Azariah into the furnace. The second member of the pair uses the catalog’s joint entry for the three. Its three members are distinct and occur in the quoted order. In the story Ezekiel revives the dead at Dura. The king who cast the three into the furnace speaks the praise after hearing the explanation. Neither speaker of praise nor prophet is one of the three companions. -/
namespace Talmud.FurnaceAndRevivalAtDura
open Catalog

def words : List String := ["תנו", "רבנן", "בשעה", "שהפיל", "נבוכדנצר", "הרשע", "את", "חנניה", "מישאל", "ועזריה", "לכבשן", "האש", "אמר", "לו", "הקב\"ה", "ליחזקאל", "לך", "והחייה", "מתים", "בבקעת", "דורא", "כיון", "שהחייה", "אותן", "באו", "עצמות", "וטפחו", "לו", "לאותו", "רשע", "על", "פניו", "אמר", "מה", "טיבן", "של", "אלו", "אמרו", "לו", "חבריהן", "של", "אלו", "מחיה", "מתים", "בבקעת", "דורא", "פתח", "ואמר", "(דניאל", "ג,", "לג)", "אתוהי", "כמה", "רברבין", "ותמהוהי", "כמה", "תקיפין", "מלכותיה", "מלכות", "עלם", "ושלטניה", "עם", "דר", "ודר", "וגו'"]

abbrev castBy : Person × Person := («nebuchadnezzar»,«chananiah-mishael-and-azariah»)
abbrev revivesAtDura : Person := «ezekiel»
abbrev praises : Person := «nebuchadnezzar»

def companions (group : Person) : List Person :=
  if group = «chananiah-mishael-and-azariah» then
    [«hananiah-of-daniel», «mishael-of-daniel», «azariah-of-daniel»]
  else []

def inPassage (p : Person) : Bool :=
  if p = «nebuchadnezzar» then decide ((words.drop 4).take 1 = ["נבוכדנצר"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 7).take 3 = ["חנניה", "מישאל", "ועזריה"]) else
  if p = «ezekiel» then decide ((words.drop 15).take 1 = ["ליחזקאל"]) else
  if p = «hananiah-of-daniel» then decide ((words.drop 7).take 1 = ["חנניה"]) else
  if p = «mishael-of-daniel» then decide ((words.drop 8).take 1 = ["מישאל"]) else
  if p = «azariah-of-daniel» then decide ((words.drop 9).take 1 = ["ועזריה"]) else
  false

theorem textualCase  :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «hananiah-of-daniel» = true ∧
     inPassage «mishael-of-daniel» = true ∧
     inPassage «azariah-of-daniel» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 2).take 10 = ["בשעה", "שהפיל", "נבוכדנצר", "הרשע", "את", "חנניה", "מישאל", "ועזריה", "לכבשן", "האש"]) ∧
    ((companions castBy.2).Nodup ∧ (companions castBy.2).length = 3 ∧ castBy.1 = «nebuchadnezzar» ∧ castBy.2 = «chananiah-mishael-and-azariah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nebuchadnezzar» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «hananiah-of-daniel» = true ∧
     inPassage «mishael-of-daniel» = true ∧
     inPassage «azariah-of-daniel» = true ∧
     inPassage «ezekiel» = true ∧
     (words.drop 15).take 6 = ["ליחזקאל", "לך", "והחייה", "מתים", "בבקעת", "דורא"] ∧
     (words.drop 46).take 2 = ["פתח", "ואמר"] ∧
     (words.drop 57).take 3 = ["מלכותיה", "מלכות", "עלם"]) ∧
    (praises ∉ companions castBy.2 ∧ revivesAtDura ∉ companions castBy.2 ∧ revivesAtDura = «ezekiel» ∧ praises = castBy.1 ∧ praises ≠ revivesAtDura) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FurnaceAndRevivalAtDura
