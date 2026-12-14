import VerifiedTalmud.Catalog
/-! 94a:16–17. Like the burning of Aaron’s sons: the first flag marks that the soul was burnt, the second that the body remained. Rabbi Yoḥanan reads “beneath his glory” as the body under the garments. Pharaoh and Sennacherib each blasphemed in person, and each was punished by God in person. -/
namespace Talmud.SennacheribAndPharaohPunished
open Catalog

def paragraph16 : List String := ["(ישעיהו", "י,", "טז)", "ותחת", "כבודו", "[יקד]", "יקוד", "כיקוד", "אש", "א\"ר", "יוחנן", "תחת", "כבודו", "ולא", "כבודו", "ממש", "כי", "הא", "דרבי", "יוחנן", "קרי", "ליה", "למאני", "מכבדותי", "רבי", "אלעזר", "אמר", "תחת", "כבודו", "ממש", "כשריפת", "בני", "אהרן", "מה", "להלן", "שריפת", "נשמה", "וגוף", "קיים", "אף", "כאן", "שריפת", "נשמה", "וגוף", "קיים"]
def paragraph17 : List String := ["תנא", "משמיה", "דרבי", "יהושע", "בן", "קרחה", "פרעה", "שחירף", "בעצמו", "נפרע", "הקב\"ה", "ממנו", "בעצמו", "סנחריב", "שחירף"]

def words : List String := paragraph16 ++ paragraph17
abbrev likeAaronsSons (soulBurnt bodyKept : Bool) := soulBurnt && bodyKept
abbrev punishedByGodHimself : List Person := [«pharaoh», «sennacherib»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["יוחנן", "תחת", "כבודו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 3 = ["רבי", "אלעזר", "אמר"]) else
  if p = «aaron» then decide ((words.drop 32).take 1 = ["אהרן"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 48).take 3 = ["יהושע", "בן", "קרחה"]) else
  if p = «pharaoh» then decide ((words.drop 51).take 1 = ["פרעה"]) else
  if p = «sennacherib» then decide ((words.drop 58).take 1 = ["סנחריב"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 35).take 4 = ["שריפת", "נשמה", "וגוף", "קיים"]) ∧
    (likeAaronsSons s b = true ↔ (s = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «aaron» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «sennacherib» = true ∧
     (words.drop 51).take 3 = ["פרעה", "שחירף", "בעצמו"]) ∧
    (punishedByGodHimself.length = 2 ∧ punishedByGodHimself.head? = some «pharaoh») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SennacheribAndPharaohPunished
