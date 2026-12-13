import VerifiedTalmud.Catalog
/-! 2:7:1–2. TEXTUAL WITNESS The witness prints two readings before the same plural confession. Keep the interpreter distinct from the biblical figure. -/
namespace Talmud.SamuelAtMizpah
open Catalog

def passage : List String := ["הלכה:", "כָּתוּב", "וַיִקָּבְצוּ", "הַמִּצְפָּתָה", "וַיִּשְׁאֲבוּ", "מַיִם", "וַיִּשְׁפְּכוּ", "לִפְנֵי", "יְי.", "וְכִי", "מַיִם", "שָׁפְכוּ.", "אֶלָּא", "מָלַמֵּד", "שֶׁשָׁפְכוּ", "אֶת", "לִבָּם", "כַּמַּיִם.", "(וַיֹּאמְרוּ", "שָׁם)", "[וַיֹּאמֶר", "שְׁמוּאֵל]", "חָטָאנוּ", "לַיי", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "לָבַשׁ", "שְׁמוּאֵל", "חַלּוּקָּן", "שֶׁלְכָּל", "יִשְׂרָאֵל."]

def readPerson (words : List String) : Option Person :=
  if words = ["[וַיֹּאמֶר","שְׁמוּאֵל]"] then some «samuel-(prophet)» else
  if words = ["רִבִּי","שְׁמוּאֵל","בַּר","רַב","יִצְחָק."] then some «rabbi-shmuel-b-yitzhak» else none

theorem distinguish :
    readPerson ((passage.drop 20).take 2) = some «samuel-(prophet)» ∧
    readPerson ((passage.drop 25).take 5) = some «rabbi-shmuel-b-yitzhak» ∧ «samuel-(prophet)» ≠ «rabbi-shmuel-b-yitzhak» := by decide

theorem variant :
    readPerson ((passage.drop 18).take 2) = none ∧
    readPerson ((passage.drop 20).take 2) = some «samuel-(prophet)» ∧
    (passage.drop 22).take 2 = ["חָטָאנוּ","לַיי"] := by decide

end Talmud.SamuelAtMizpah
