import VerifiedTalmud.Catalog
/-! 4:10:3–4. The answer reads the clause as a return to settled territory, whatever the exact province. A true flag marks a treatment with a fixed price, which is charged to her marriage contract. An open-ended cure is paid from the estate. -/
namespace Talmud.HealingFromKetubahOrEstate
open Catalog

def paragraph3 : List String := ["וּבַכֹּהֲנוֹת", "אֲהַדְרִינִיךְ", "לִמְדִינְתָּא.", "מָה.", "לִמְדִינְתָּה", "מַמָּשׁ.", "לְיִישׁוּב."]
def paragraph4 : List String := ["תַּנֵּי", "רַבָּן", "שֶׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "כָּל", "מַכָּה", "שֶׁיֵּשׁ", "לָהּ", "קִיצָה", "מִתְרַפֶּה", "מִכְּתוּבָתָהּ.", "וְשֶׁאֵין", "לָהּ", "קִיצָה", "מִתְרַפְּאָה", "מִן", "הַנְכָסִין.", "כְּהָדָא.", "חָדָא", "אִיתָא", "אֲתַת", "לְגַבֵּי", "רִבִּי", "יוֹחָנָן.", "אָמַר", "לָהּ.", "קְצַץ", "הוּא", "אַסְיָיךְ.", "אָמְרָה", "לֵיהּ.", "לָא.", "לֹא", "כֵן", "אָמַר", "רִִבִּי", "חַגַּי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אַל", "תַּעַשׂ", "עַצְמָךְ", "כְּעֹרְכֵי", "הַדַּיָינִין.", "שֶׁלֹּא", "לְגַלֹּות", "לְיָחִיד", "אֶת", "דִּינוֹ.", "יְדַע", "הָיָה", "בָהּ", "שֶׁהִיא", "כְשֵׁירָה."]

def words : List String := paragraph3 ++ paragraph4
abbrev clauseMet (settled exactProvince : Bool) := settled
abbrev fromKetubah (fixedCost : Bool) := fixedCost

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 9).take 3 = ["שֶׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-haggai» then decide ((words.drop 43).take 2 = ["רִִבִּי", "חַגַּי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 47).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 3).take 4 = ["מָה.", "לִמְדִינְתָּה", "מַמָּשׁ.", "לְיִישׁוּב."]) ∧
    (clauseMet true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 12).take 7 = ["כָּל", "מַכָּה", "שֶׁיֵּשׁ", "לָהּ", "קִיצָה", "מִתְרַפֶּה", "מִכְּתוּבָתָהּ."] ∧
     (words.drop 19).take 6 = ["וְשֶׁאֵין", "לָהּ", "קִיצָה", "מִתְרַפְּאָה", "מִן", "הַנְכָסִין."]) ∧
    (fromKetubah f = false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HealingFromKetubahOrEstate
