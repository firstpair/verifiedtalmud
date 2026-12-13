import VerifiedTalmud.Catalog
/-! 4:4:6. Among the four bare instructions, Rabbi Natan permits withdrawal for delivery instructions. The two views agree exactly on instructions to acquire or accept the document. The explicit refusal considered later is outside this set. Two instructions yield different results for Rabbi Natan precisely when one, and only one, also distinguishes him from Rabbi Yehuda HaNasi. -/
namespace Talmud.NathanAndTheFourInstructions
open Catalog

def words : List String := ["רִבִּי", "חַגַּי", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "רִבִּי", "כְּרִבִּי", "יוֹסֵי", "וְרִבִּי", "נָתָן", "כְּרִבּי", "יוּדָה", "דְּתַנִּינָן", "תַּמָּן", "אֵיפְשִׁי", "שֶׁתְּקַבֵּל", "לָהּ.", "אֶלָּא", "הָא", "לָךְ", "וְתֵן", "לָהּ", "אִם", "רָצָה", "לְהַחֲזִיר", "יַחֲזִיר.", "מַתְנִיתָא", "דְּרִבִּי", "דְּתַנֵּי", "אָמְרָה", "הָבֵא", "לִי", "גִיטִּי", "וְהָלַךְ", "וְאָמַר", "לוֹ", "אִשְׁתָּךְ", "אָמְרָה", "הִתְקַבֵּל", "לִי", "גִיטִּי", "הוֹלִיכוֹ", "לָהּ", "וּנְתָנוֹ", "לָהּ", "זַכֵּה", "לָהּ", "הִתְקַבֵּל", "לָהּ.", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר", "דִּבְרֵי", "רִבִּי.", "רִבִּי", "נָתָן", "אוֹמֵר", "הוֹלִיכוֹ", "לָהּ", "וּנְתָנוֹ", "לָהּ", "אִם", "רָצָה", "לְהַחֲזִיר", "יַחֲזִיר.", "זַכֵּה", "לָהּ", "וְהִתְקַבֵּל", "לָהּ", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר.", "רִבִּי", "אוֹמֵר", "בְּכוּלָּן", "לֹא", "יַחֲזִיר", "עַד", "שֶׁיֹּאמַר", "לוֹ", "אֵי", "אֶיפְשִׁי", "שֶׁתְּקַבְּלִי", "אֶלָּא", "שֶׁתּוֹלִיכִי", "לָהּ.", "וִקַשְׁיָא", "עַל", "דְּרִבִּי.", "הָא", "לָךְ", "מִדִּיבּוּרִי", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר.", "וִקַשְׁיָיא", "עַל", "דְּרִבִּי", "נָתָן.", "הָא", "לָךְ", "מִדִּיבּוּרָא", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר.", "רִבִּי", "חוּנָא", "אָמַר", "נַעֲשֶׂה", "שְׁלוּחוֹ", "וּשְׁלוּחָהּ.", "אִיסָּה", "אָמַר", "כּוּלְּהוֹן", "דְּתַנִּינָן", "שְׁלוּחוֹ", "וּשְׁלוּחָהּ", "מְגוּרֶשֶׁת", "וְאֵינָהּ", "מְגוּרֶשֶׁת.", "אָמַר", "לֵיהּ", "וּמָה", "בְיָדָךְ.", "וְאָמַר", "רִבִּי", "זְעִירָא", "חִיָיה", "בַּר", "בּוּן", "אָדָא", "בַּר", "תַּחְלִיפָא", "בְּשֵׁם", "רַב", "הוֹשַׁעְיָה", "מַה", "פְלִיגִין", "בְּשֶׁהִפְלִיגוּ", "דַעְתּוֹן", "לְעִנְיָינִים", "אֲחֵרִים", "אֲבָל", "אִם", "הָיוּ", "עֲסוּקִין", "בְּאוֹתוֹ", "עִנְיָין", "גֶּט", "הוּא.", "וְהָכָא", "אֲפִילוּ", "הֵן", "עֲסוּקִין", "בְּאוֹתוֹ", "הָעִנְיָין", "הִיא", "הַמַּחְלוֹקֶת."]

inductive Order where
 | carry | give | acquire | accept
 deriving DecidableEq
def retract (o : Order) (nathan : Bool) := nathan && (o == .carry || o == .give)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 55).take 2 = ["דִּבְרֵי", "רִבִּי."]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 57).take 2 = ["רִבִּי", "נָתָן"]) else
  if p = «rabbi-haggai» then decide ((words.drop 0).take 2 = ["רִבִּי", "חַגַּי"]) else
  false

theorem textualCase (o : Order) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 57).take 11 = ["רִבִּי", "נָתָן", "אוֹמֵר", "הוֹלִיכוֹ", "לָהּ", "וּנְתָנוֹ", "לָהּ", "אִם", "רָצָה", "לְהַחֲזִיר", "יַחֲזִיר."] ∧
     (words.drop 68).take 9 = ["זַכֵּה", "לָהּ", "וְהִתְקַבֵּל", "לָהּ", "אִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר."]) ∧
    (retract o true = retract o false ↔ o = .acquire ∨ o = .accept) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Order) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 42).take 8 = ["הוֹלִיכוֹ", "לָהּ", "וּנְתָנוֹ", "לָהּ", "זַכֵּה", "לָהּ", "הִתְקַבֵּל", "לָהּ."] ∧
     (words.drop 77).take 5 = ["רִבִּי", "אוֹמֵר", "בְּכוּלָּן", "לֹא", "יַחֲזִיר"]) ∧
    (retract a true ≠ retract b true ↔ ((retract a true = retract a false) ↔ retract b true ≠ retract b false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NathanAndTheFourInstructions
