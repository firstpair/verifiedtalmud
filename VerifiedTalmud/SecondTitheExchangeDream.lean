import VerifiedTalmud.Catalog
/-! 2:3:4–5. The teaching gives the number two. What is counted is settled by the Mishnah and is not modeled. False marks redeeming the coin itself, when it is treated as poor. True marks exchanging other coins onto it, when it is treated as good. -/
namespace Talmud.SecondTitheExchangeDream
open Catalog

def paragraph4 : List String := ["תַּנֵּי", "בֶּן", "עֲזַאי", "אוֹמֵר", "שְׁתַּיִם.", "רִבִּי", "זְעִירָא", "אָמַר", "מַה", "בְחֶלְמָה", "מֵיכַל", "לְעוּלָּא", "בַּר", "יִשְׁמָעֵאל", "קוּפְּדָה", "שְׁמֵינָה.", "לְמָחָר", "אָתָא", "שָׁאַל", "לֵיהּ.", "אָמַר", "לֵיהּ", "לָמָּה", "שְׁתַּיִם.", "אָמַר", "לֵיהּ", "מִתּוֹךְ", "שֶׁאַתְּ", "אוֹמֵר", "לֹו", "כֵן", "הוּא", "דוֹחֵק", "עַצְמוֹ", "וּפוֹדֶה", "אוֹתָהּ."]
def paragraph5 : List String := ["חִזְקִיָּה", "אָמַר", "כְּשֶׁהוּא", "מְחַלְּלָהּ", "עוֹשֶׂה", "אוֹתָהּ", "כְּרָעָה.", "וּכְשֶׁהוּא", "מְחַלֵּל", "עָלֶיהָ", "עוֹשֶׂה", "אוֹתָהּ", "כְּיָפָה.", "וְהָא", "תַנִּינָן", "בּוֹרֵר", "אֶת", "הַיָּפָה", "שֶׁבָּהֶן", "וּמְחַלְלָן", "עָלֶיהָ.", "וְיָבוֹר", "אֶת", "הָרָעָה", "וְיַעֲשֶׂה", "אוֹתָהּ", "כְּיָפָה.", "אָמַר", "רִבִּי", "יוֹנָה", "אֲנִי", "אוֹמֵר", "הִיא", "הָיְתָה", "מַעֲשֵׂר", "שֵׁינִי."]

def words : List String := paragraph4 ++ paragraph5
abbrev treatedAsGood (exchangedOnto : Bool) := exchangedOnto

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 1).take 2 = ["בֶּן", "עֲזַאי"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 1 = ["זְעִירָא"]) else
  if p = «ulla-bar-yishmael» then decide ((words.drop 11).take 3 = ["לְעוּלָּא", "בַּר", "יִשְׁמָעֵאל"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 36).take 1 = ["חִזְקִיָּה"]) else
  if p = «rabbi-yonah» then decide ((words.drop 65).take 1 = ["יוֹנָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «ulla-bar-yishmael» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 0).take 5 = ["תַּנֵּי", "בֶּן", "עֲזַאי", "אוֹמֵר", "שְׁתַּיִם."]) ∧
    (n = 2 → n = 1 + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «ulla-bar-yishmael» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 38).take 11 = ["כְּשֶׁהוּא", "מְחַלְּלָהּ", "עוֹשֶׂה", "אוֹתָהּ", "כְּרָעָה.", "וּכְשֶׁהוּא", "מְחַלֵּל", "עָלֶיהָ", "עוֹשֶׂה", "אוֹתָהּ", "כְּיָפָה."]) ∧
    (treatedAsGood d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SecondTitheExchangeDream
