import VerifiedTalmud.Catalog
/-! 72a:10–11. Groups are numbered as asked: 0 Persians (David’s legions), 1 Ḥabbarim (angels of destruction), 2 Ishmaelites (demons of the outhouse), 3 Babylonian scholars (ministering angels). Levi is Levi ben Sisi, Rabbi’s companion. Places are numbered as listed: 0 Homanya (Ammonites), 1 Masgariya (all mamzerim), 2 Bireka (brothers who exchange wives), 3 Bireta DeSatya. Rabbi Aḥi son of Rabbi Yoshiya, who excommunicated Bireta DeSatya, is taken to be the catalog’s rabbi-achai-b-yoshiah. -/
namespace Talmud.PersiansHabbarimAndScholarsOfBabylonia
open Catalog

def paragraph10 : List String := ["א\"ל", "רבי", "ללוי", "הראני", "פרסיים", "אמר", "ליה", "דומים", "לחיילות", "של", "בית", "דוד", "הראני", "חברין", "דומין", "למלאכי", "חבלה", "הראני", "ישמעאלים", "דומין", "לשעירים", "של", "בית", "הכסא", "הראני", "תלמידי", "חכמים", "שבבבל", "דומים", "למלאכי", "השרת"]
def paragraph11 : List String := ["כי", "הוה", "ניחא", "נפשיה", "דרבי", "אמר", "הומניא", "איכא", "בבבל", "כולה", "עמונאי", "היא", "מסגריא", "איכא", "בבבל", "כולה", "דממזירא", "היא", "בירקא", "איכא", "בבבל", "שני", "אחים", "יש", "שמחליפים", "נשותיהם", "זה", "לזה", "בירתא", "דסטיא", "איכא", "בבבל", "היום", "סרו", "מאחרי", "המקום", "דאקפי", "פירא", "בכוורי", "בשבתא", "ואזיל", "וצדו", "בהו", "בשבתא", "ושמתינהו", "ר'", "אחי", "ברבי", "יאשיה", "ואישתמוד", "אקרא", "דאגמא", "איכא", "בבבל", "אדא", "בר", "אהבה", "יש", "בה"]

def words : List String := paragraph10 ++ paragraph11
abbrev angelic (group : Nat) : Bool := group = 1 || group = 3
abbrev mamzerPlace (place : Nat) : Bool := place = 1 || place = 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["רבי", "ללוי"]) else
  if p = «levi-b-sisi» then decide ((words.drop 1).take 2 = ["רבי", "ללוי"]) else
  if p = «rabbi-achai-b-yoshiah» then decide ((words.drop 77).take 3 = ["אחי", "ברבי", "יאשיה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 12).take 5 = ["הראני", "חברין", "דומין", "למלאכי", "חבלה"]) ∧
    (angelic 1 = true ∧ angelic 3 = true ∧ angelic 0 = false ∧ angelic 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-achai-b-yoshiah» = true ∧
     (words.drop 43).take 6 = ["מסגריא", "איכא", "בבבל", "כולה", "דממזירא", "היא"]) ∧
    (mamzerPlace 1 = true ∧ mamzerPlace 2 = true ∧ mamzerPlace 0 = false ∧ mamzerPlace 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PersiansHabbarimAndScholarsOfBabylonia
