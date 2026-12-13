import VerifiedTalmud.Catalog
/-! 2:1:6. Rabbi Ḥizkiya reports Rabbi Yaakov bar Aḥa’s calculation. Starting at twenty or older and spending at least forty years in the wilderness gives sixty or more, with equality forcing both lower bounds. In a forty-year interval, the excess above sixty at the end equals the excess above twenty at departure. -/
namespace Talmud.TwentyAtTheExodus
open Catalog

def words : List String := ["לְשִׁשִׁים", "מִיתָה", "הָאֲמוּרָה", "בַתּוֹרָה.", "רִבִּי", "חִזְקִיָּה", "בְשֵׁם", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "כְּתִיב", "אִם", "יִרְאֶה", "אִישׁ", "בָּאֲנָשִׁים", "הָאֵלֶּה", "הַדּוֹר", "הָרָע", "הַזֶּה", "וגו׳.", "הַגַּע", "עַצְמָךְ", "שֶׁיָּצָא", "מִמִּצְרַיִם", "בֶּן", "עֶשְׂרִים", "שָׁנָה", "וְעוֹד", "עָשָׂה", "בַמִּדְבָּר", "אַרְבָּעִים", "שָׁנָה", "וָמֵת.", "נִמְצֵאת", "אוֹמֵר", "הַמֵּת", "לְשִֹׁשִּׁים", "שָׁנָה", "מִיתָה", "הָאֲמוּרָה", "בַתּוֹרָה.", "וּכְתִיב", "תָּבוֹא", "בְכֶלַח", "אֱלֵי", "קָבֶר."]

def endAge (age years : Nat) := age + years

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 4).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 7).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  false

theorem textualCase (a y : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 23).take 11 = ["שֶׁיָּצָא", "מִמִּצְרַיִם", "בֶּן", "עֶשְׂרִים", "שָׁנָה", "וְעוֹד", "עָשָׂה", "בַמִּדְבָּר", "אַרְבָּעִים", "שָׁנָה", "וָמֵת."]) ∧
    (20 ≤ a → 40 ≤ y → 60 ≤ endAge a y ∧ (endAge a y = 60 ↔ a = 20 ∧ y = 40)) := by
  refine ⟨by decide, ?_⟩
  unfold endAge
  omega

theorem consequence (a : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 34).take 8 = ["נִמְצֵאת", "אוֹמֵר", "הַמֵּת", "לְשִֹׁשִּׁים", "שָׁנָה", "מִיתָה", "הָאֲמוּרָה", "בַתּוֹרָה."]) ∧
    (20 ≤ a → endAge a 40 - 60 = a - 20) := by
  refine ⟨by decide, ?_⟩
  unfold endAge
  omega

end Talmud.TwentyAtTheExodus
