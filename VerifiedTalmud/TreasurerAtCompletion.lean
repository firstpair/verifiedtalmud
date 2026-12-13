import VerifiedTalmud.Catalog
/-! 5:3:5. For produce consecrated before completion, the explanation offered to Reish Lakish yields exemption exactly when the treasurer counts as the owner. In this proposed explanation only prior consecration makes the distinction between owner and outsider decisive. -/
namespace Talmud.TreasurerAtCompletion
open Catalog

def words : List String := ["מָתִיב", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "לְרִבִּי", "יוֹחָנָן", "וְהָתַנִּינָן", "הִקְדִּישָׁן", "עַד", "שֶׁלֹּא", "נִגְמְרוּ", "וּגְמָרָן", "הַגִּיזְבָּר", "וְאַחַר", "כָּךְ", "פְּדָיָין", "פְּטוּרִין.", "הֲרֵי", "גִּיזְבָּר", "כְּאַחֵר", "הוּא", "וְאַתְּ", "אָמַר", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "אָמַר", "לֵיהּ", "תִּיפְתָּר", "כְּמָאן", "דְּאָמַר", "גִּזְבָּר", "כְּבַעֲלִין", "וּדְלֹא", "כְרִבִּי", "יוֹסֵי", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "הוּא", "גִּיזְבָּר", "הוּא", "אַחֵר."]

def exemption (consecrated treatedAsOwner : Bool) := consecrated && treatedAsOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["לְרִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (owner : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 10 = ["הִקְדִּישָׁן", "עַד", "שֶׁלֹּא", "נִגְמְרוּ", "וּגְמָרָן", "הַגִּיזְבָּר", "וְאַחַר", "כָּךְ", "פְּדָיָין", "פְּטוּרִין."] ∧
     (words.drop 29).take 5 = ["תִּיפְתָּר", "כְּמָאן", "דְּאָמַר", "גִּזְבָּר", "כְּבַעֲלִין"]) ∧
    (exemption true owner = true ↔ owner = true) := by
  refine ⟨by decide, ?_⟩
  cases owner <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 4 = ["הֲרֵי", "גִּיזְבָּר", "כְּאַחֵר", "הוּא"] ∧
     (words.drop 34).take 10 = ["וּדְלֹא", "כְרִבִּי", "יוֹסֵי", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "הוּא", "גִּיזְבָּר", "הוּא", "אַחֵר."]) ∧
    (exemption c true ≠ exemption c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TreasurerAtCompletion
