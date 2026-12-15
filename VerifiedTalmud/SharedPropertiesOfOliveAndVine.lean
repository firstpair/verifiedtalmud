import VerifiedTalmud.Catalog
/-! 1:4:6. Each input records presence of the proposed property in a source species. Require positive commonality. Follow the bracketed negative reading. Assume exactly one of the two species has the property. -/
namespace Talmud.SharedPropertiesOfOliveAndVine
open Catalog

def words : List String := ["יָצָא", "זַיִת", "וְלִימֵּד", "עַל", "כָּל", "הָאִילָנוֹת", "פֵּיאָה.", "יָצָא", "כֶּרֶם", "וְלִימֵּד", "עַל", "כָּל", "הָאִילָנוֹת", "פֶּרֶט.", "וּכְשֵׁם", "שֶׁיָּצָא", "זַיִת", "וְלִימֵּד", "עַל", "הָאִילָנוֹת", "פֵּיאָה.", "כָּךְ", "יָצָא", "כֶּרֶם", "וְלִימֵּד", "עַל", "כָּל", "הָאִילָנוֹת", "פֶּרֶט.", "אָמַר", "רִבִּי", "אָבִין", "דָּבָר", "שֶׁהוּא", "שָׁוֶה", "לִשְׁנֵיהֶן", "מְלַמֵּד.", "וְדָבָר", "(שֶׁהוּא)", "[שְׁאֵינוֹ]", "שָׁוֶה", "בִשְׁנֵֵיהֶן", "אֵינוֹ", "מְלַמֵּד."]

abbrev transferable (olive vine : Bool) := olive && vine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 29).take 3 = ["אָמַר", "רִבִּי", "אָבִין"]) else
  false

theorem textualCase (o v : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 7 = ["יָצָא", "זַיִת", "וְלִימֵּד", "עַל", "כָּל", "הָאִילָנוֹת", "פֵּיאָה."] ∧
     (words.drop 7).take 7 = ["יָצָא", "כֶּרֶם", "וְלִימֵּד", "עַל", "כָּל", "הָאִילָנוֹת", "פֶּרֶט."] ∧
     (words.drop 32).take 5 = ["דָּבָר", "שֶׁהוּא", "שָׁוֶה", "לִשְׁנֵיהֶן", "מְלַמֵּד."]) ∧
    (transferable o v = true ↔ o = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 37).take 7 = ["וְדָבָר", "(שֶׁהוּא)", "[שְׁאֵינוֹ]", "שָׁוֶה", "בִשְׁנֵֵיהֶן", "אֵינוֹ", "מְלַמֵּד."]) ∧
    (transferable b (!b) = false ∧ transferable (!b) b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SharedPropertiesOfOliveAndVine
