import VerifiedTalmud.Catalog
/-! 1:5:15. He bowed at “Blessed are You” and straightened when he came to the Name. The flags mark the word “Blessed” and the Name. Ḥanan bar Ba, who reports it, has no catalog entry; Rabbi Yirmeyah adds that one must not bend like a lizard. Shmuel: “the Lord straightens the bent”; Rabbi Ammi: “he was in awe before My Name”, so the bowing comes before the Name. -/
namespace Talmud.BowingAtBlessedStraightAtTheName
open Catalog

def words : List String := ["תַּנִּי", "וּבִלְבַד", "שֶׁלֹּא", "יָשׁוּחַ", "יוֹתֵר", "מִדַּאי.", "אָמַר", "רִבִּי", "יִרְמְיָה", "וּבִלְחוּד", "דְּלֹא", "יַעֲבִיד", "כְּהָדֵין", "חַרְדּוֹנָה", "אֶלָּא", "כָּל", "עַצְמוֹתָי", "תֹאמַרְנָה", "יי", "מִי", "כָמוֹךָ.", "מִילְתָא", "דְּחָנָן", "בַּר", "בָּא", "פְּלִיגָא", "דְּחָנָן", "בַּר", "בָּא", "אָמַר", "לַחֲבֵרַיָּא", "נֵימוֹר", "לְכוֹן", "מִילְתָא", "טָבָא", "דְּחָמִית", "לְרַב", "עָבֵיד", "וָאָמְרִיתָהּ", "קוֹמֵי", "שְׁמוּאֵל", "וְקָם", "וְנָשַׁק", "עַל", "פּוּמִי.", "בָּרוּךְ", "אַתָּה", "שׁוֹחֵחַ.", "בָּא", "לְהַזְכִּיר", "אֶת", "הַשֵּׁם", "זוֹקֵף.", "שְׁמוּאֵל", "אָמַר", "אֲנָא", "אָמְרִית", "טַעֲמָא", "יי", "זוֹקֵף", "כְּפוּפִים.", "אָמַר", "רִבִּי", "אַמִּי", "לֹא", "מִסְתַּבְּרָא", "אֶלָּא", "מִפְּנֵי", "שְׁמִי", "נִיחַת", "הוּא.", "אָמַר", "רִבִּי", "אָבוּן", "אִילּוּ", "הֲוָה", "כְתִיב", "בִּשְׁמִי", "נִיחַת", "הוּא", "יֵאוּת.", "לֵית", "כְּתִיב", "אֶלָּא", "מִפְּנֵי", "שְׁמִי", "נִיחַת", "הוּא.", "קוֹדֶם", "עַד", "שֶׁלֹּא", "הִזְכִּיר", "אֶת", "הַשֵּׁם", "כְּבָר", "נִיחַת", "הוּא."]

abbrev bowed (atBlessed atName : Bool) := atBlessed && !atName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 3 = ["רִבִּי", "יִרְמְיָה", "וּבִלְחוּד"]) else
  if p = «rav» then decide ((words.drop 36).take 2 = ["לְרַב", "עָבֵיד"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 53).take 3 = ["שְׁמוּאֵל", "אָמַר", "אֲנָא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 62).take 3 = ["רִבִּי", "אַמִּי", "לֹא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 45).take 8 = ["בָּרוּךְ", "אַתָּה", "שׁוֹחֵחַ.", "בָּא", "לְהַזְכִּיר", "אֶת", "הַשֵּׁם", "זוֹקֵף."]) ∧
    (bowed true false = true ∧ bowed b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b n : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 55).take 6 = ["אֲנָא", "אָמְרִית", "טַעֲמָא", "יי", "זוֹקֵף", "כְּפוּפִים."]) ∧
    (bowed b n = true ↔ (b = true ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

end Talmud.BowingAtBlessedStraightAtTheName
