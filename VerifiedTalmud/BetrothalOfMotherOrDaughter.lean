import VerifiedTalmud.Catalog
/-! 3:11:1. Compare restrictions from the two competing statements without finding an actual betrothal. The daughter makes no matching admission. The mother’s claim binds her in the reverse direction. Keep this asymmetry separate from the question following Rav Huna about displacing a certain marriage because of a doubtful claim. -/
namespace Talmud.BetrothalOfMotherOrDaughter
open Catalog

def words : List String := ["משנה:", "קִידַּשְׁתִּי", "אֶת", "בִּתֵּךְ", "וְהִיא", "אוֹמֶרֶת", "לֹא", "קִידַּשְׁתָּ", "אֶלָּא", "אוֹתִי", "הוּא", "אָסוּר", "בִּקְרוֹבוֹת", "קְטַנָּה", "וּקְטַנָּה", "מוּתֶּרֶת", "בִּקְרוֹבָיו.", "הוּא", "מוּתָּר", "בִּקְרוֹבוֹת", "גְּדוֹלָה", "וּגְּדוֹלָה", "אֲסוּרָה", "בִּקְרוֹבָיו."]
def context3s11p2 : List String := ["הלכה:", "קִידַּשְׁתִּי", "אֶת", "בִּתֵּךְ", "כול׳.", "רַב", "חוּנָא", "אָמַר.", "מְפַתִּים", "אוֹתוֹ", "לִיתֵּן", "גֵּט", "וְכוֹפִין", "אוֹתוֹ", "לִיתֵּן", "קְנָס.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "חָבֵר", "וְהָיָה", "יוֹדֵעַ", "שֶׁחַיָיב", "גֵּט", "וּקְנָס", "וְהָלַךְ", "וְנָשָׂא", "אֶת", "אֲחוֹתָהּ.", "מוֹצִיאִין", "אֶת", "הַוַודַּאי", "מִפְּנֵי", "הַסָּפֵק."]


inductive Relation where
  | daughter | mother
  deriving DecidableEq
def barsHim (r : Relation) := decide (r = .daughter)
def barsHer (r : Relation) := decide (r = .mother)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context3s11p2.drop 5).take 3 = ["רַב", "חוּנָא", "אָמַר."]) else
  false

theorem hisAccount (r : Relation) :
    ((words.drop 1).take 3 = ["קִידַּשְׁתִּי", "אֶת", "בִּתֵּךְ"] ∧
     (words.drop 10).take 7 = ["הוּא", "אָסוּר", "בִּקְרוֹבוֹת", "קְטַנָּה", "וּקְטַנָּה", "מוּתֶּרֶת", "בִּקְרוֹבָיו."]) ∧
    (barsHim r = true ∧ barsHer r = false ↔ r = .daughter) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem opposingStatement (r : Relation) :
    (inPassage «rav-huna» = true ∧
     (context3s11p2.drop 29).take 5 = ["מוֹצִיאִין", "אֶת", "הַוַודַּאי", "מִפְּנֵי", "הַסָּפֵק."] ∧
     (words.drop 6).take 4 = ["לֹא", "קִידַּשְׁתָּ", "אֶלָּא", "אוֹתִי"] ∧
     (words.drop 17).take 7 = ["הוּא", "מוּתָּר", "בִּקְרוֹבוֹת", "גְּדוֹלָה", "וּגְּדוֹלָה", "אֲסוּרָה", "בִּקְרוֹבָיו."]) ∧
    (barsHim r ≠ barsHer r ∧ (barsHer r = true ↔ r = .mother)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BetrothalOfMotherOrDaughter
