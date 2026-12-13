import VerifiedTalmud.Catalog
/-! 5:1:1. The rulings differ only for a denial outside court when another person administered the oath. An oath taken on one’s own initiative removes the difference. Under Rabbi Meir’s rule, moving the denial into court matters exactly when a denial occurred under an oath administered by someone else. -/
namespace Talmud.MeirOnTheDepositsOath
open Catalog

def words : List String := ["משנה:", "שְׁבוּעַת", "הַפִּקָּדוֹן", "נוֹהֶגֶת", "בָּאֲנָשִׁים", "וּבַנָּשִׁים", "וּבָרְחוֹקִים", "וּבַקְּרוֹבִים", "בַּכְּשֵׁירִים", "וּבַפְּסוּלִים", "בִּפְנֵי", "בֵית", "דִּין", "וְשֶׁלֹּא", "בִפְנֵי", "בֵית", "דִּין", "מִפִּי", "עַצְמוֹ.", "וּמִפִּי", "אֲחֵר", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיִּכְפּוֹר", "בּוֹ", "בְּבֵית", "דִּין", "דִּבְרֵי", "רַבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים", "בֵּין", "מִפִּי", "עַצְמוֹ", "בֵּין", "מִפִּי", "אֲחֵרִים", "כֵּיוָן", "שֶׁכָּפַר", "בּוֹ", "חַיָיב.", "וְחַיָיב", "עַל", "זְדוֹן", "שְׁבוּעָה", "וְעַל", "שִׁגְגָתָהּ", "עִם", "זְדוֹן", "הַפִּיקָּדוֹן", "וְאֵינוֹ", "חַיָיב", "עַל", "שִׁגְגָתוֹ.", "וּמֶה", "חַיָיב", "עַל", "זְדוֹנָהּ", "אָשָׁם", "בְּכֶסֶף", "שְׁקָלִים:"]

def meir (denial own court : Bool) := denial && (own || court)
def sages (denial : Bool) := denial

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 29).take 2 = ["רַבִּי", "מֵאִיר."]) else
  false

theorem textualCase (d o c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 12 = ["וּמִפִּי", "אֲחֵר", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיִּכְפּוֹר", "בּוֹ", "בְּבֵית", "דִּין", "דִּבְרֵי", "רַבִּי", "מֵאִיר."] ∧
     (words.drop 31).take 12 = ["וַחֲכָמִים", "אוֹמְרִים", "בֵּין", "מִפִּי", "עַצְמוֹ", "בֵּין", "מִפִּי", "אֲחֵרִים", "כֵּיוָן", "שֶׁכָּפַר", "בּוֹ", "חַיָיב."]) ∧
    (meir d o c ≠ sages d ↔ d = true ∧ o = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> cases c <;> decide

theorem consequence (d o : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 10).take 9 = ["בִּפְנֵי", "בֵית", "דִּין", "וְשֶׁלֹּא", "בִפְנֵי", "בֵית", "דִּין", "מִפִּי", "עַצְמוֹ."] ∧
     (words.drop 19).take 9 = ["וּמִפִּי", "אֲחֵר", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיִּכְפּוֹר", "בּוֹ", "בְּבֵית", "דִּין"]) ∧
    (meir d o true ≠ meir d o false ↔ d = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.MeirOnTheDepositsOath
