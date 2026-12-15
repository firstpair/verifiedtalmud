import VerifiedTalmud.Catalog
/-! 17a:1–3. The first flag marks Rabbi Yoḥanan’s view, the second a place Shmuel listed (Kerakh, Mushkhei, Ḥidkei, Domakya). On his view all of them are for disqualification. The first flag marks descent through a daughter, the second a gentile mother. Your son from a Jewish woman is your son, your son from a gentile woman is her son, and Ravina infers that your daughter’s son from a gentile is your son. -/
namespace Talmud.YourSonAndHerSon
open Catalog

def paragraph1 : List String := ["זו", "חדייב", "נהר", "גוזן", "זו", "גינזק", "וערי", "מדי", "זו", "חמדן", "וחברותיה", "ואמרי", "לה", "זו", "ניהר", "וחברותיה", "חברותיה", "מאן", "אמר", "שמואל", "כרך", "מושכי", "חידקי", "ודומקיא", "א\"ר", "יוחנן", "וכולן", "לפסול"]
def paragraph2 : List String := ["כי", "אמריתה", "קמיה", "דשמואל", "א\"ל", "בנך", "הבא", "מן", "ישראלית", "קרוי", "בנך", "ואין", "בנך", "הבא", "מן", "העובדת", "כוכבים", "קרוי", "בנך", "אלא", "בנה"]
def paragraph3 : List String := ["והאיכא", "בנות", "ואמר", "רבינא", "ש\"מ", "בן", "בתך", "הבא", "מן", "העובד", "כוכבים", "קרוי", "בנך", "גמירי", "דבנתא", "דההוא", "דרא", "איצטרויי", "אצטרו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev unfitPlace (yochananView listed : Bool) : Bool := yochananView && listed
abbrev calledYourSon (viaDaughter gentileMother : Bool) : Bool := viaDaughter || !gentileMother

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 2 = ["אמר", "שמואל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «ravina-(i)» then decide ((words.drop 51).take 2 = ["ואמר", "רבינא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 26).take 2 = ["וכולן", "לפסול"]) ∧
    (unfitPlace true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 33).take 6 = ["בנך", "הבא", "מן", "ישראלית", "קרוי", "בנך"]) ∧
    (calledYourSon false false = true ∧ calledYourSon false true = false ∧ calledYourSon true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YourSonAndHerSon
