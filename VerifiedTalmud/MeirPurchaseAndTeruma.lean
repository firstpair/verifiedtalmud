import VerifiedTalmud.Catalog
/-! 2:4:14. For unfinished fruit, Rabbi Meir’s purchase test and Rabbi Eliezer’s teruma test agree exactly when the two triggering events agree. In a comparison holding all other grounds fixed, once completion suffices the two extra triggers make no difference. Only unfinished fruit can expose the difference between them. -/
namespace Talmud.MeirPurchaseAndTeruma
open Catalog

def words : List String := ["נִיחָא", "לֶאֱכֹל", "חַיָיב", "לִקְצוֹת", "חַיָיב.", "אָמַר", "רִבִּי", "לָעְזָר", "דְּרִבִּי", "מֵאִיר", "הִיא", "דְּרִבִּי", "מֵאִיר", "אָמַר", "מִקַּח", "טוֹבֵל", "בְּפֵירוֹת", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתָּן.", "אָמַר", "רִבִּי", "לָעְזָר", "רִבִּי", "מֵאִיר", "וְרִבִּי", "לִיעֶזֶר", "שְׁנֵיהֶן", "אָמְרוּ", "דָבָר", "אֶחָד.", "כְּמָה", "דְּרִבִּי", "לִיעֶזֶר", "אָמַר", "תְּרוּמָה", "טוֹבֶלֶת", "בְּפֵירוֹת", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתָּן.", "כֵּן", "רִבִּי", "מֵאִיר", "אָמַר", "מִקַּח", "טוֹבֵל", "בְּפֵירוֹת", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתָּן."]

def fixedBy (complete event : Bool) := complete || event

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 2 = ["וְרִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (p t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 31).take 10 = ["כְּמָה", "דְּרִבִּי", "לִיעֶזֶר", "אָמַר", "תְּרוּמָה", "טוֹבֶלֶת", "בְּפֵירוֹת", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתָּן."] ∧
     (words.drop 41).take 10 = ["כֵּן", "רִבִּי", "מֵאִיר", "אָמַר", "מִקַּח", "טוֹבֵל", "בְּפֵירוֹת", "שֶׁלֹּא", "נִגְמְרָה", "מְלַאכְתָּן."]) ∧
    (fixedBy false p = fixedBy false t ↔ p = t) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (c p t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 23).take 8 = ["רִבִּי", "מֵאִיר", "וְרִבִּי", "לִיעֶזֶר", "שְׁנֵיהֶן", "אָמְרוּ", "דָבָר", "אֶחָד."]) ∧
    (fixedBy c p ≠ fixedBy c t ↔ c = false ∧ p ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> cases t <;> decide

end Talmud.MeirPurchaseAndTeruma
