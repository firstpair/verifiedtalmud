import VerifiedTalmud.Catalog
/-! 2:6:7–8. The first flag marks something to be charged with. The saying about the plank between two roofs, by Rabbi Ba bar Bina, teaches that the charge is pressed only in danger. He makes the angel of death his creditor, so the first flag is true, and the claim is then collected when there is danger. -/
namespace Talmud.AccusedInTimeOfDanger
open Catalog

def paragraph7 : List String := ["אָמַר", "רִבִּי", "בָּא", "בַּר", "בִּינָה.", "נֶסֶר", "שֶׁהוּא", "מָתוּחַ", "מִגָּג", "לְגָג", "אֲפִילוּ", "רָחַב", "כַּמָּה", "אָסוּר", "לְהַלֵּךְ", "עָלָיו.", "לָמָּה.", "אֶלָּא", "מִיכָּן", "שֶׁאֵין", "הַשָּׂטָן", "מְקַטְרֵג", "אֶלָּא", "בְשָׁעַת", "הַסַּכָּנָה."]
def paragraph8 : List String := ["רַב", "אָמַר.", "הַיּוֹשֵׁב", "בָּבַיִת", "מְרוֹעְרָע", "עוֹשֶׁה", "מַלְאַךְ", "הַמָּוֶת", "דַנִיסְטֵיס", "שֶׁלּוֹ.", "דִּכְתִיב", "יַשִּׁי", "מָוֶת", "עָלֵימוֹ.", "כְּמַה", "דְתֵימָר", "כִּי", "תַשֶּׁה", "בְרֵעֲךָ", "מַשַּׁאת", "מְאוּמָה."]

def words : List String := paragraph7 ++ paragraph8
abbrev accused (hasDebt danger : Bool) := hasDebt && danger

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 25).take 1 = ["רַב"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["שֶׁאֵין", "הַשָּׂטָן", "מְקַטְרֵג", "אֶלָּא", "בְשָׁעַת"]) ∧
    (accused h false = false ∧ (accused h true = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 30).take 4 = ["עוֹשֶׁה", "מַלְאַךְ", "הַמָּוֶת", "דַנִיסְטֵיס"]) ∧
    (accused true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AccusedInTimeOfDanger
