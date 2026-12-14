import VerifiedTalmud.Catalog
/-! 45a:4. The first flag marks a child of a gentile father and the second the tradition Rabbi Ami reports. On that tradition the child is a mamzer. Rabbi Elazar is taken as Rabbi Elazar ben Pedat and Rabbi Ḥanina as Rabbi Ḥanina bar Ḥama, the Amoraim of that generation. He cites Rabbi Yoḥanan, Rabbi Elazar and Rabbi Ḥanina, three Sages. The catalog spells Rabbi Tanḥum’s father רב חייא; the Hebrew here has דרבי חייא. -/
namespace Talmud.CaptiveRedeemedAtTiberias
open Catalog

def words : List String := ["רבי", "אחא", "שר", "הבירה", "ור'", "תנחום", "בריה", "דרבי", "חייא", "איש", "כפר", "עכו", "פרוק", "הנהו", "שבוייתא", "דאתו", "מארמון", "לטבריא", "הוה", "חדא", "דאעברא", "מעובד", "כוכבים", "ואתו", "לקמיה", "דר'", "אמי", "אמר", "להו", "ר'", "יוחנן", "ור'", "אלעזר", "ור'", "חנינא", "דאמרי", "עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "ממזר"]

abbrev mamzerChild (gentileFather amiTradition : Bool) := gentileFather && amiTradition
abbrev authorities (a b c : Nat) : Nat := a + b + c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-acha-sar-habirah» then decide ((words.drop 0).take 4 = ["רבי", "אחא", "שר", "הבירה"]) else
  if p = «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» then decide ((words.drop 4).take 8 = ["ור'", "תנחום", "בריה", "דרבי", "חייא", "איש", "כפר", "עכו"]) else
  if p = «rabbi-ammi» then decide ((words.drop 25).take 2 = ["דר'", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 31).take 2 = ["ור'", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 33).take 2 = ["ור'", "חנינא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-acha-sar-habirah» = true ∧
     inPassage «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 36).take 9 = ["עובד", "כוכבים", "ועבד", "הבא", "על", "בת", "ישראל", "הולד", "ממזר"]) ∧
    (mamzerChild g true = g ∧ mamzerChild g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-acha-sar-habirah» = true ∧
     inPassage «rabbi-tanhum-son-of-rav-hiyya-of-kefar-akko» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 29).take 6 = ["ר'", "יוחנן", "ור'", "אלעזר", "ור'", "חנינא"]) ∧
    (authorities 1 1 1 = 3 ∧ authorities a b c = authorities c a b) := by
  refine ⟨by decide, ?_⟩
  unfold authorities
  omega

end Talmud.CaptiveRedeemedAtTiberias
