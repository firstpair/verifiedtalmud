import VerifiedTalmud.Catalog
/-! 16:1:8. The flags mark that the person wrote the book and that its content is good. Even if good, the writer’s hand is condemned. The flags mark that the words came from a ruler and that they were spoken in error. Like an error from a ruler’s mouth, they came true. -/
namespace Talmud.HandThatWroteTheAggadaBook
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "חֲמַא", "חַד", "סֵפֶר", "דַּאֲגָדָה.", "אֲמַר.", "אִי", "מַה", "כְתִב", "טַבָּאוּת.", "תִקְטַע", "יְדָא", "דְכָתְבָתָהּ.", "אֲמַר", "לֵיהּ", "חַד.", "אָבוֹי", "דְהַהוּא", "גַבְרָא", "כָתְבָהּ.", "אֲמַר", "לֵיהּ.", "כֵּן", "אָמַרְתִּי.", "תִקְטַע", "יְדָא", "דְכָתְבָתָהּ.", "וַהֲוָות", "לֵיהּ", "כֵּן", "כִּשְׁגָגָה", "שֶׁיּוֹצָא", "מִלִּפְנֵי", "הַשַּׁלִּיט."]

abbrev condemned (wroteIt contentGood : Bool) : Bool := wroteIt
abbrev cameTrue (rulersWord inError : Bool) : Bool := rulersWord

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חִיָיה", "בַּר", "בָּא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 9).take 7 = ["אִי", "מַה", "כְתִב", "טַבָּאוּת.", "תִקְטַע", "יְדָא", "דְכָתְבָתָהּ."]) ∧
    (condemned true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (r e : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 33).take 4 = ["כִּשְׁגָגָה", "שֶׁיּוֹצָא", "מִלִּפְנֵי", "הַשַּׁלִּיט."]) ∧
    (cameTrue r e = true → r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

end Talmud.HandThatWroteTheAggadaBook
