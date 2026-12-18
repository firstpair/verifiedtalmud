import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:7. Compare the two names after dropping punctuation and the differing title prefixes. Rabbi Joshua ben Levi is cited after the first instruction and before the second occurrence of the endorsed name. -/
namespace Talmud.ShimonBedRuling
open Catalog

def words : List String := ["תַּנִּי", "דַּרְגֶּשׁ", "נִזְקֶפֶת", "וְאֵינָהּ", "נִכְפֵּית.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר", "שׁוֹמֵט", "קלבינטרין", "שֶׁלָּהּ", "וְדַיּוֹ.", "רִבִּי", "יוֹסָה", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הֲלָכָה", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "מִיטָּה", "שֶׁנַּיקְלִיטֶיהָ", "עוֹלִין", "וְיוֹרְדִין", "בָּה", "שׁוֹמְטָן", "וְדַיּוֹ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 6).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 6).take 1 = ["שִׁמְעוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 18).take 1 = ["יְהוֹשֻׁעַ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹסָה"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 26).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase  :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    ((inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר"] ∧
     (words.drop 21).take 5 = ["הֲלָכָה", "כְּרִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר."]) ∧
    (hits.length = 2 ∧ (((words.drop 6).take 3).map letters) = (((words.drop 23).take 3).map letters))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    ((inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 10).take 4 = ["שׁוֹמֵט", "קלבינטרין", "שֶׁלָּהּ", "וְדַיּוֹ."] ∧
     (words.drop 17).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"] ∧
     (words.drop 33).take 2 = ["מִיטָּה", "שֶׁנַּיקְלִיטֶיהָ"]) ∧
    (hits.headD 0 < 10 ∧ 10 < 18 ∧ 18 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 33)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonBedRuling
