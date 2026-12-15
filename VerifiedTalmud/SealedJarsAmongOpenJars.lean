import VerifiedTalmud.Catalog
/-! 3:5:2–3. True represents sealed. Model a jar initially unlike its surroundings and subsequently made like them. Jonah’s preceding almond question remains separate. Use Zeira’s classifications for a grocer and a householder after the item is taken back. No physical resealing is assumed. -/
namespace Talmud.SealedJarsAmongOpenJars
open Catalog

def paragraph2 : List String := ["הלכה:", "רִבִּי", "יוֹנָה", "בָעֵי.", "הָא", "שְׁקֵידֵי", "פֶרֶךְ", "לֹא."]
def paragraph3 : List String := ["מַתְנִיתָא", "בִּסְתוּמָה", "בֵּין", "הַסְּתוּמוֹת.", "אֲבָל", "סְתוּמָה", "בֵּין", "הַפְּתוּחוֹת", "וְנִפְתְּחָה", "אוֹ", "פְתוּחָה", "בֵּין", "הַסְּתוּמוֹת", "וְנִסְתְּמָה", "צְרִיכוֹת", "שִׁיעוּר", "אֶחָד.", "הֵיךְ", "אֶיפְשָׁר", "לִפְתוּחָה", "אֶצֶל", "הַסְּתוּמוֹת.", "אָמַר", "רִבִּי", "זְעִירָה.", "תִּיפְתָּר", "בִּפְתוּחָה", "אֶצֶל", "הַחֶנְוָונִי", "שֶׁהִיא", "כִסְתוּמָה", "אֶצֶל", "בַּעַל", "הַבַּיִת.", "וְהָתַנִּי", "וְנִסְתְּמָה.", "תִּיפְתָּר", "שֶׁחָזַר", "[בַּעַל", "הַבַּיִת]", "וּנְטָלָהּ."]

def words : List String := paragraph2 ++ paragraph3
abbrev changedToMatch (sealed others finalState : Bool) := xor sealed others && decide (finalState = others)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav-zera» then decide ((words.drop 31).take 2 = ["רִבִּי", "זְעִירָה."]) else
  false

theorem textualCase (s o f : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 8).take 4 = ["מַתְנִיתָא", "בִּסְתוּמָה", "בֵּין", "הַסְּתוּמוֹת."] ∧
     (words.drop 12).take 13 = ["אֲבָל", "סְתוּמָה", "בֵּין", "הַפְּתוּחוֹת", "וְנִפְתְּחָה", "אוֹ", "פְתוּחָה", "בֵּין", "הַסְּתוּמוֹת", "וְנִסְתְּמָה", "צְרִיכוֹת", "שִׁיעוּר", "אֶחָד."]) ∧
    (changedToMatch s o f = true ↔ s ≠ o ∧ f = o) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 30).take 3 = ["אָמַר", "רִבִּי", "זְעִירָה."] ∧
     (words.drop 34).take 8 = ["בִּפְתוּחָה", "אֶצֶל", "הַחֶנְוָונִי", "שֶׁהִיא", "כִסְתוּמָה", "אֶצֶל", "בַּעַל", "הַבַּיִת."] ∧
     (words.drop 44).take 5 = ["תִּיפְתָּר", "שֶׁחָזַר", "[בַּעַל", "הַבַּיִת]", "וּנְטָלָהּ."]) ∧
    (changedToMatch false true true = true ∧ changedToMatch false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SealedJarsAmongOpenJars
