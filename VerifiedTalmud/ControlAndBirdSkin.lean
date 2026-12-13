import VerifiedTalmud.Catalog
/-! 14:1:5. Keep the tests for prior possession and the permitted material of a mezuzah separate. No inference about other requirements is made. -/
namespace Talmud.ControlAndBirdSkin
open Catalog

def words : List String := ["חַיָּה", "וָעוֹף", "שֶׁבִּרְשׁוּתוֹ", "הַצָּדָן", "פָּטוּר", "וְהַחוֹבֵל", "בָּהֶן", "חַיָיב.", "לֹא", "אָמְרוּ", "אֶלָּא", "שֶׁבִּרְשׁוּת", "אָדָם.", "הָא", "אִם", "אֵינָן", "בִּרְשׁוּת", "אָדָם", "חַיָיב.", "אָמַר", "רִבִּי", "יוֹסֵה.", "הָדָא", "אָמְרָה.", "שׁוֹר", "שֶׁמָּרַד", "הַצָּדוֹ", "בַשַּׁבָּת", "חַיָיב.", "רַבָּנִן", "דְּקַיְסָרִין", "בְּשֵׁם", "רַב", "אֲבִדָן.", "עוֹר", "עוֹף", "מוֹתָּר", "לִכְתוֹב", "עָלָיו", "מְזוּזָּה."]

def captureLiability (controlled : Bool) := !controlled
def supported (p : Person) (birdSkin : Bool) := decide (p = «rav-avidan») && birdSkin

def inPassage (p : Person) : Bool :=
  if p = «rav-avidan» then decide ((words.drop 32).take 2 = ["רַב", "אֲבִדָן."]) else
  false

theorem possessed (c : Bool) :
    ((words.drop 3).take 2 = ["הַצָּדָן", "פָּטוּר"] ∧
     (words.drop 13).take 6 = ["הָא", "אִם", "אֵינָן", "בִּרְשׁוּת", "אָדָם", "חַיָיב."]) ∧
    (captureLiability c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem independent (c : Bool) :
    (inPassage «rav-avidan» = true ∧
     (words.drop 29).take 5 = ["רַבָּנִן", "דְּקַיְסָרִין", "בְּשֵׁם", "רַב", "אֲבִדָן."] ∧
     (words.drop 34).take 6 = ["עוֹר", "עוֹף", "מוֹתָּר", "לִכְתוֹב", "עָלָיו", "מְזוּזָּה."]) ∧
    (supported «rav-avidan» true = true ∧ captureLiability c ≠ captureLiability (!c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ControlAndBirdSkin
