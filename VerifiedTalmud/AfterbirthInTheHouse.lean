import VerifiedTalmud.Catalog
/-! 26a:10–12. The flags record an afterbirth in the house and Rabbi Shimon’s view. He holds the offspring dissolved before it emerged. -/
namespace Talmud.AfterbirthInTheHouse
open Catalog

def paragraph10 : List String := ["מתני׳", "שליא", "בבית", "הבית", "טמא", "לא", "שהשליא", "ולד", "אלא", "שאין", "שליא", "בלא", "ולד"]
def paragraph11 : List String := ["רבי", "שמעון", "אומר", "נימוק", "הולד", "עד", "שלא", "יצא"]
def paragraph12 : List String := ["גמ׳", "תנו", "רבנן", "שליא", "תחלתה", "דומה", "לחוט", "של", "ערב", "וסופה", "דומה", "כתורמוס", "וחלולה", "כחצוצרת", "ואין", "שליא", "פחותה", "מטפח", "רבי", "שמעון", "בן", "גמליאל", "אומר", "שליא", "דומה", "לקורקבן", "של", "תרנגולין", "שהדקין", "יוצאין", "ממנה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev houseImpure (afterbirth shimonView : Bool) := afterbirth && !shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 4 = ["רבי", "שמעון", "אומר", "נימוק"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 39).take 5 = ["רבי", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 8 = ["לא", "שהשליא", "ולד", "אלא", "שאין", "שליא", "בלא", "ולד"]) ∧
    (houseImpure true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 5 = ["נימוק", "הולד", "עד", "שלא", "יצא"]) ∧
    (houseImpure a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AfterbirthInTheHouse
