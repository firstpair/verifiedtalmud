import VerifiedTalmud.Catalog
/-! 3:1:8. Rabbi Yudan rejects creating co-wife status after death. Under this restriction even a new connection leaves the prior status unchanged. Changing a previously permitted case to a prohibited one through this route requires both a later tie and the rejected principle that it counts. -/
namespace Talmud.YudanNoLaterCoWife
open Catalog

def words : List String := ["הָיָה", "לַשְּׁנִיָיה", "צָרָה.", "כוֹנֵס", "אֶת", "הַצָּרָה", "וּמְקַיֵים", "אֶת", "אִשְׁתּוֹ", "וְאָסוּר", "בַּשְּׁנִיָיה.", "הָדָא", "הִיא", "מוּתָּר", "הוּא", "אָדָם", "בַּאֲחוֹת", "צָרַת", "חֲלוּצָתוֹ.", "וִיהֵא", "אָסוּר", "בַּצָּרָה", "מִשּׁוּם", "צָרַת", "אֲחוֹת", "חֲלוּצָתוֹ.", "אָמַר", "רִבִּי", "יוּדָן.", "אִילּוּ", "בִיקֵּשׁ", "לִבְעוֹל", "אֶת", "הַצָּרָה", "עַד", "שֶׁלֹּא", "כָנַס", "שֶׁמָּא", "אֵינוֹ", "מוּתָּר", "בָּהּ.", "כַּתְּחִילָּה", "הוּא", "מוּתָּר", "בָּהּ", "וּבְסוֹף", "הוּא", "אָסוּר.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "נִמְצֵאתָה", "עוֹשֶׂה", "צָרָה", "לְאַחַר", "מִיתָה.", "וְאֵין", "צָרָה", "לְאַחַר", "מִיתָה."]

def barred (original newTie countsLater : Bool) := original || (newTie && countsLater)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 27).take 2 = ["רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (old later : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 0).take 3 = ["הָיָה", "לַשְּׁנִיָיה", "צָרָה."] ∧
     (words.drop 48).take 13 = ["אִם", "אוֹמֵר", "אַתְּ", "כֵּן", "נִמְצֵאתָה", "עוֹשֶׂה", "צָרָה", "לְאַחַר", "מִיתָה.", "וְאֵין", "צָרָה", "לְאַחַר", "מִיתָה."]) ∧
    (barred old later false = old) := by
  refine ⟨by decide, ?_⟩
  cases old <;> cases later <;> decide

theorem consequence (old later accept : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 41).take 7 = ["כַּתְּחִילָּה", "הוּא", "מוּתָּר", "בָּהּ", "וּבְסוֹף", "הוּא", "אָסוּר."] ∧
     (words.drop 57).take 4 = ["וְאֵין", "צָרָה", "לְאַחַר", "מִיתָה."]) ∧
    ((old = false ∧ barred old later accept = true) ↔ old = false ∧ later = true ∧ accept = true) := by
  refine ⟨by decide, ?_⟩
  cases old <;> cases later <;> cases accept <;> decide

end Talmud.YudanNoLaterCoWife
