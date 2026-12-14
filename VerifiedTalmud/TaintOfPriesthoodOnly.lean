import VerifiedTalmud.Catalog
/-! 10:5:2. Record the attribution in this line. The flag marks a case where the only concern is a taint to the priesthood. The court does not impose that taint. -/
namespace Talmud.TaintOfPriesthoodOnly
open Catalog

def words : List String := ["הלכה:", "אָמְרוּ", "לָהּ", "מֵת", "בַּעֲלֵיךְ", "כול׳.", "אָמְרוּ", "לָהּ", "מֵת", "בַּעֲלֵיךְ", "וְנִתְקַדְּשָׁה", "כול׳.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי.", "אֵין", "לָהּ", "אֶלָּא", "מִשּׁוּם", "זֵיהוּם", "כְּהוּנָּה", "וְאֵין", "בֵּית", "דִּין", "מְזָהֲמִין", "אוֹתָהּ."]

abbrev source (p : Person) : Option Person := if p = «rabbi-yochanan-b-napacha» then some «rabbi-yannai» else none
abbrev courtDisqualifies (taintOnly : Bool) := !taintOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 16).take 1 = ["יַנַּאי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 12).take 5 = ["רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי."]) ∧
    (source «rabbi-yochanan-b-napacha» = some «rabbi-yannai» ∧ source «rabbi-yannai» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 17).take 11 = ["אֵין", "לָהּ", "אֶלָּא", "מִשּׁוּם", "זֵיהוּם", "כְּהוּנָּה", "וְאֵין", "בֵּית", "דִּין", "מְזָהֲמִין", "אוֹתָהּ."]) ∧
    (courtDisqualifies true = false ∧ (courtDisqualifies t = true ↔ t = false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TaintOfPriesthoodOnly
