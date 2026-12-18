import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReturnedToFruit
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:15.
MODELING: For the described case of organisms now within the fruit, compare current position with the history test in Rav's account. Count even the reported exit to the rim. -/

def history (p : Person) (inside : Prop) (edge : Prop) (exited : Prop) (barred : Prop) := p=rav ∧ (edge → exited) ∧ (inside → (barred ↔ exited))

def location (inside : Prop) (barred : Prop) := inside → ¬barred

def attribution15 : List String := ["דַּם", "שֶׁעַל", "הַכִּכָּר", "גּוֹרְדוֹ", "וְאוֹכְלוֹ.", "וְאִם", "הָיָה", "מִבֵּין", "שִׁינָּיו", "אוֹכְלוֹ", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "שֶׁקֶץ", "שֶׁבְּזִיזִין", "וּזְבוּבִין", "וּבַהֲגָזִין", "וּבִשְׁקָצִים", "וּבִרְמָשִׂים", "יָכוֹל", "בִּזְמָן", "שֶׁהָוּא", "בְּפֵירִי.", "תַּלְמוּד", "לוֹמַר", "טְמֵאִים", "הֵן", "בִּזְמָן", "שֶׁהֵן", "בִּפְנֵי", "עַצְמָן", "וְלֹא", "בִּזְמָן", "שֶׁהֵן", "בְּפֵירִי.", "יָכוֹל", "אֲפִילוּ", "יָצְאוּ", "וְחָזְרוּ.", "תַּלְמוּד", "לוֹמַר", "טְמֵאִים", "הֵם", "וַאֲפִילוּ", "יָצְאוּ", "וְחָזְרוּ.", "רַב", "חִיָיה", "בַּר", "אַשִּׁי", "בְשֵׁם", "רַב", "אֲפִילוּ", "יָצְאוּ", "עַל", "שְׂפַת", "אוֹכֶל", "וְחָזְרוּ", "הֲרֵי", "אֵלּוּ", "אֲסוּרִין."]

def participant (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((attribution15.drop 45).take 4 = ["רַב", "חִיָיה", "בַּר", "אַשִּׁי"]) else
  false

theorem rimIsEnough (inside : Prop) (edge : Prop) (exited : Prop) (barred : Prop) : (participant «rav-chiya-b-ashi» = true) ∧
    (history rav inside edge exited barred → inside → edge → barred ∧ ¬location inside barred) := by
  refine ⟨by decide, ?_⟩
  unfold history location at *
  grind

theorem limitsOfReconstruction (inside : Prop) (edge : Prop) (exited : Prop) (barred : Prop) : (participant «rav-chiya-b-ashi» = true) ∧
    (history rav inside edge exited barred → inside → (¬barred → ¬edge) ∧ (barred → history rav inside False exited barred)) := by
  refine ⟨by decide, ?_⟩
  unfold history at *
  grind

end Talmud.ReturnedToFruit
