import VerifiedTalmud.Catalog
/-! 8:3:5. Accepting Rabbi Yirmeya’s proposed analogy and then adding Rabbi Mana’s concern changes the decision only for ordinary preparation that resembles trade. In the stricter model, changes in commercial appearance affect the permission exactly where ordinary preparation could otherwise justify the sale. -/
namespace Talmud.YirmeyaAndTheMarketAnalogy
open Catalog

def words : List String := ["טַבָּח", "כֹּהֵן", "שֶׁנִּתְמַנֶּה", "לוֹ", "בְּכוֹר", "מַהוּ", "מִקְטְעָתָהּ", "קוּפָּדִין", "וּמְזַבֵּנַתָּהּ", "גַוְא", "שׁוּקָא.", "רִבִּי", "יִרְמְיָה", "סָבַר", "מֵימַר", "שָׁרֵי", "מִן", "הָדָא", "אֶת", "שֶׁדַּרְכּוֹ", "לֵיאָגֵד", "בַּבַּיִת", "אוֹגְדִין", "אוֹתוֹ", "בַשּׁוּק.", "אָמַר", "רִבִּי", "מָנָא", "כָּל", "גַּרְמָא", "הִיא", "אָמְרָה", "דְהוּא", "אָסוּר", "שֶׁלֹּא", "יְהֵא", "כְעוֹשֶׂה", "סְחוֹרָה", "בְגוּפוֹ."]

def permitted (ordinary looksCommercial strict : Bool) := ordinary && !(strict && looksCommercial)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 26).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 13).take 3 = ["סָבַר", "מֵימַר", "שָׁרֵי"] ∧
     (words.drop 18).take 7 = ["אֶת", "שֶׁדַּרְכּוֹ", "לֵיאָגֵד", "בַּבַּיִת", "אוֹגְדִין", "אוֹתוֹ", "בַשּׁוּק."]) ∧
    (permitted a b false ≠ permitted a b true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 34).take 5 = ["שֶׁלֹּא", "יְהֵא", "כְעוֹשֶׂה", "סְחוֹרָה", "בְגוּפוֹ."]) ∧
    (permitted a true true ≠ permitted a false true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.YirmeyaAndTheMarketAnalogy
